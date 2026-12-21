# JSON の参照パーサー

[ドキュメント](../README.ja.md) · [仕様](README.ja.md) · [English](implementation.md)

`JsonText.parse` は文字列から JSON の構文木を作る。重複した名前の項目もすべて残す。

[`JsonText.parse_exact`](../../Impl/JsonTextLean.lean) は、任意の文字列 `s` と木 `v` について `parse s = some v ↔ Text s v` を証明する。バイト列から読む `parseBytes_iff` は `Wire` との同値を示す。どちらも入力全体を扱う。

この [`ExactParser`](../../Spec/JsonText/Conformance.lean) という条件は RFC 8259 §9 の受理義務より強い。受け入れる入力が文法にちょうど一致し、返す木も文法で定まる。

## JSON Schema と組み合わせる

リポジトリのルートで `lake build Weblib JsonTextLean JsonSchemaLean` を実行し、以下を `lake env lean --stdin` で試せる。

```lean
import JsonTextLean
import JsonSchemaLean
import JsonSchema.FromText
open JsonSchema

def checkText (s : Schema) (input : String) : Option Bool :=
  ((JsonText.parse input).bind fromTree).map (s.validate ·)

example (s : Schema) (input : String) :
    checkText s input = some true ↔ s.AcceptsText input :=
  (acceptsText_iff JsonText.parse_exact Schema.validate_conforms).symm

def name : Schema := .allOf [.assertion (.type .string), .assertion (.minLength 1)]
#eval checkText name r#"{"a":0,"a":1}"#  -- none
#eval checkText name "?"          -- none
#eval checkText name r#""""#      -- some false
#eval checkText name r#""京""#    -- some true
```

| 入力 | 結果 | どこで決まるか |
| --- | --- | --- |
| `{"a":0,"a":1}` | `none` | 構文木は作れるが `fromTree` が名前の重複を拒否 |
| `?` | `none` | パーサーが文法違反を検出 |
| `""` | `some false` | 文字列は空なので `minLength` を満たさない |
| `"京"` | `some true` | 1 文字以上の文字列 |

証明が特徴づけるのは `some true` になる条件だ。`none` の原因はこの返り値だけでは区別できない。`acceptsText_iff` は同じ条件を満たす別のパーサーや判定器にも使える。スキーマ `s` は Lean の値として渡している。[`validate`](../jsonschema/implementation.ja.md) で JSON のスキーマ文書を読む経路はこの例と異なる。

## 証明を読む

1. [字句](../../Impl/JsonTextLean/Lexer.lean)は仕様の `Token.next` を繰り返す。成功するたびに残りの文字数が減る。失敗したときに空白以外が残れば拒否する。
2. [構文](../../Impl/JsonTextLean/Parser.lean)はトークン数を再帰の上限に使う。[健全性と完全性](../../Impl/JsonTextLean/Correctness.lean)で、成功すれば文法の導出があり、導出があればその上限で足りることを示す。
3. [全体](../../Impl/JsonTextLean.lean)は値一つの後に未消費のトークンがないことを要求する。`parseBytes` は Lean の UTF-8 検査を通し、先頭の BOM は除去しない。

この実装は小さな入力と証明に向けている。処理系のスタックやメモリは有限であり、深い入れ子や長い文字列で使い切りうる。さらに `fromTree` は指数を展開するため、短い数値でも非常に大きな有理数になりうる。外部入力に使うには資源上限と中断の扱いが別途必要になる。

## 外部との照合

Nix では `nix develop -c lake test -- JsonText` で実行できる。手動でデータを指定する場合は次の手順を使う。

[JSONTestSuite の固定版](https://github.com/nst/JSONTestSuite/tree/1ef36fa01286573e846ac449e8683f8833c5b26a/test_parsing)を使う任意の検査。Linux で深い入れ子の事例に対応するため、検査プロセスのスタック上限を 256 MiB とした。

```sh
suite=$(mktemp -d)
rev=1ef36fa01286573e846ac449e8683f8833c5b26a
git -C "$suite" init -q
git -C "$suite" fetch --depth=1 https://github.com/nst/JSONTestSuite.git "$rev"
git -C "$suite" checkout -q FETCH_HEAD -- test_parsing
WEBLIB_JSON_SUITE="$suite/test_parsing" lake test -- JsonText
```

[検査コード](../../Interop/JsonText/Suite.lean)はバイト列を直接渡す。`y_` 95 件と `n_` 188 件がすべて一致。期待結果の指定がない `i_` 35 件は 21 件を受理し、14 件を拒否した。`WEBLIB_JSON_SUITE` が未指定なら `lake test` は実行ファイルのビルドまで行い、この照合を未実行と記録する。存在しないパスを指定すると検査は失敗する。
