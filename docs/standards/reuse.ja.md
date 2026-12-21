# Lean、Std、Mathlib のどこまでを使うか

[ドキュメント](../README.ja.md) · [地図](README.ja.md) · [English](reuse.md) · [条文の移植](porting.ja.md)

パッケージの選定は[依存方針](../../policy/README.ja.md)と[再利用の棚卸し](../../policy/reuse.ja.md)を参照してください。

JSON のオブジェクトを辞書で表すと、同じキーが二度現れたという情報が失われる。既存の型を選ぶ前に、規格が区別する入力を二つ選び、その違いを残せるか確かめる。Lean と Mathlib は v4.37.1 で確認した。Weblib 本体は Lean の同梱モジュールだけでビルドできる。

## 値に変換する前に確かめること

- [RFC 3339 §§5.6–5.7](https://www.rfc-editor.org/rfc/rfc3339.html#section-5.6) の `2024-02-29` と `2025-02-29` はどちらも `full-date` の生成規則を満たす。暦の条件を追加すると後者だけに対応する日がない。両方を [Lean で証明](../../examples/Porting/Date.lean)した。
- [RFC 3986 §3.2.3](https://www.rfc-editor.org/rfc/rfc3986.html#section-3.2.3) の `port = *DIGIT` は `65536` を含む。[ポートの例](../../examples/Porting/Port.lean)では文法への所属と `UInt16` の範囲外であることを証明した。`Std.Http.URIReference.parse?` が `x://example.com:65535/` を受理し `x://example.com:65536/` を拒否することは `#guard` で観測した。

ポート番号では変換前の構文に `UInt16` を使うと、文法が許す入力を取りこぼす。一方、日付では暦で無効な値を区別できることが `Valid` に必要だ。

## 用途別に選ぶ Lean と Std の型

| 必要なもの | 使える定義 | 適用範囲 |
| --- | --- | --- |
| バイト、文字、エスケープ | `ByteArray`、`Char`、`String`、`Fin 65536` | [JSON の符号単位](../../Spec/JsonText/Unicode.lean)は単独のサロゲートも保持する。スカラーへの復号に成功してから `String` を使う |
| オブジェクト | `List (α × β)` と [`Lean.Json.obj`](https://github.com/leanprover/lean4/blob/v4.37.1/src/Lean/Data/Json/Basic.lean) | 後者は木構造のマップ。重複の検出や出現順が必要な段階ではリストを使い、RPC に渡すときに変換する |
| 数、添字、順序 | `Nat`、`Int`、`Rat`、`Fin n`、`List.Perm` | [正確な十進数](../../Spec/JsonText/Number.lean)や [Schema の有理数](../../Spec/JsonSchema/Value.lean)、バッチの順列に使える。`Rat` のすべてが有限十進表記を持つとは限らない |
| 文字列の読み取り | [`Std.Internal.Parsec.String`](https://github.com/leanprover/lean4/blob/v4.37.1/src/Std/Internal/Parsec/String.lean) | [ABNF の転記](../../Spec/Abnf/Notation.lean)だけに使う。内部 API の変更はここに閉じ込める。選択に優先順位のない文法の意味は [`Derives`](../../Spec/Abnf.lean) で定める |
| 暦 | [`Std.Time.PlainDate.ofYearMonthDay?`](https://github.com/leanprover/lean4/blob/v4.37.1/src/Std/Time/Date/PlainDate.lean) | [日付の定義](../../Spec/FullDate.lean)では実在しない日付を拒否できる部分関数を使う。暦の実装と RFC 3339 の規則の一般的な同値は未証明 |
| IP アドレス | [`Std.Net.IPv4Addr.ofParts` と `IPv6Addr.ofParts`](https://github.com/leanprover/lean4/blob/v4.37.1/src/Std/Net/Addr.lean) | 4 個の `UInt8` または 8 個の `UInt16` に変換した後の値に使える。入力の綴りやゼロ圧縮の正しさは別に示す |
| URI | [`Std.Http.URI.Port`](https://github.com/leanprover/lean4/blob/v4.37.1/src/Std/Http/Data/URI/Basic.lean) | ポート番号を持つ場合は `UInt16`。汎用 URI の構文をそのまま表すには範囲が狭い |

## Mathlib と接続する

別のプロジェクトで Mathlib と組み合わせた例を紹介する。

[Mathlib の `Language Nat`](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/Language.lean) は自然数の列の集合。式 `e` に対して `{xs | Derives g e xs}` を取る。[接続の証明](../../examples/Mathlib/Language.lean)は、文法 `g` を任意に固定すれば、再帰を含んでも次の三つが成り立つと示す。

| ABNF | 言語上の演算 | 定理 |
| --- | --- | --- |
| `a / b` | 和集合 `A + B` | `language_alt` |
| `a b` | 連接 `A * B` | `language_seq` |
| `*a` | 0 回以上の有限連接 `KStar.kstar A` | `language_star` |

選択の順番は語の所属に影響しない。語の分解が一意とも限らない。ここから先、[文脈自由文法](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/ContextFreeGrammar.lean)へ移すには範囲や反復を有限の規則に展開し、生成する言語の一致を示す必要がある。[正規表現](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/RegularExpressions.lean)は正規な部分に使える。ECMA-262 の構文や後方参照までの一致は別問題だ。

### 証明を手元で検査する

リポジトリのルートから実行する。`/path/to/mathlib4` は [Mathlib v4.37.1 のこのコミット](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf)の作業ディレクトリに置き換える。通常の `lake build` と `lake test` はこのファイルを検査しない。

```sh
lake build Abnf
root=$PWD
(
  cd /path/to/mathlib4
  lake exe cache get Mathlib/Computability/Language.lean
  lake env bash -c 'LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH" lean "$1/examples/Mathlib/Language.lean"' _ "$root"
)
```
