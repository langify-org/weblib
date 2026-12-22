# Lean 4 のモジュール・命名・公開 API 規約

[規約一覧](README.ja.md) · [English](lean-style.md) · [信頼性と import](trust.ja.md) · [移植の手引き](../docs/standards/porting.ja.md)

## モジュールを公開する

分野名は PascalCase とし、対応する名前空間を使います。定義と基本的な定理は近くに置きます。大きな分野では `Spec/JsonPointer/Grammar.lean` のように役割ごとに分割し、公開する入口から import します。

| 新しい分野 | 配置と登録 | 検査 |
| --- | --- | --- |
| 形式仕様 | `Spec/<Subject>.lean` を作り、[lakefile.toml](../lakefile.toml) に `srcDir = "Spec"` の `[[lean_lib]]` を `<Subject>` という名前で登録します。[Weblib.lean](../Weblib.lean) で `<Subject>` を import します | `lake test -- spec` |
| 参照実装 | `Impl/<Subject>Lean.lean` を作り、`srcDir = "Impl"` の `[[lean_lib]]` を `<Subject>Lean` という名前で登録します。[AuditAll.lean](../tools/AuditAll.lean) で `<Subject>Lean` を import します | `lake test -- proofs` |

import だけのファイルも含め、Spec と Impl の全モジュールに各監査の入口から到達できるようにします。既存ライブラリにサブモジュールを追加するときは、監査の入口から既に到達できるモジュールで import します。`Weblib.lean` に Impl を持ち込みません。最初は Spec だけでもかまいません。

## 原典が区別するケースを保つ

- 条文が区別する二例を選び、[再利用の棚卸し](../docs/records/reuse.ja.md)と候補の仮定を確認して表現を選びます。原典が着目する入力単位、順序、重複、表記を保ちます。たとえば [`/01`](../docs/standards/porting.ja.md) はオブジェクトのメンバーを指せます。構文解析時に数値に変換するとキーの表記を失います。
- 構文、解釈、利用側の判断を分けます。許容する結果は `Prop` の関係で、実際に選ぶ処理は関数で表します。拒否、情報不足、資源の枯渇を区別します。判定器と仕様の同値を主張するには、受理と拒否の両方を示します。
- 状態を持つプロトコルでは、主体、初期状態、遷移、観測可能な事象、履歴に残す情報を定めます。順序、並行性、永続化、時刻、通信路、外部の暗号処理に関係する仮定を明記します。安全性の主張には脅威モデルが必要です。逐次実行の証明を並行要求に適用するには別の論証が必要です。[状態を持つプロトコル](../docs/principles.ja.md#状態を持つプロトコル)も参照してください。

## 公開 API の命名と文書化

分野で使われている語彙に合わせます。新しい宣言では意味が対応する場合に次の名前を推奨します。

| 役割 | 命名と例 |
| --- | --- |
| 命題 | 構文は `Syntax`、妥当性は `Valid`、導出は `Derives`、実装に対する契約は `Conforms` |
| 関数 | lowerCamelCase を使い、真偽値の判定は `is*`、構文の読み取りは `parse`、表現の変換は `decode` と `encode` |
| 定理 | 同値は `*_iff`、一意性は `*_unique`、適合性は `*_conforms`、往復性は `*_roundtrip`。往復の向きを型で示す |

ファイル冒頭の import に続けて `/-!` で始まるモジュールコメントを書き、`#` の見出し、規格名、版、節、対象範囲を示します。新しい公開宣言の直前には `/-- … -/` の docstring を置きます。条文に対応する場合は版と節を引用し、主体、入力単位、観測結果、境界条件や例外を記します。導いた結果には契約、仮定、適用範囲を明記します。[必要な権利表示](trust.ja.md#原典と第三者の権利)を維持します。

```lean
import JsonPointer

/-!
# JSON Pointer syntax
RFC 6901 (April 2013), §§3–4. This example checks syntax before lookup.
-/

namespace PointerExample

/-- RFC 6901 (April 2013), §§3–4. A reader checks a decoded string.
The empty string denotes the root. `/01` is valid even when array lookup would fail. -/
def isPointer (s : String) : Bool := JsonPointer.isPointer s

end PointerExample
```

## 公開 API を変更する

既存の import、完全修飾名、型、挙動を維持します。意図的な破壊的変更は PR に明示し、必要な理由と移行例を示します。呼び出し側、文書、[棚卸しの根拠](coverage.ja.md#データ形式)を更新し、影響を受ける公開 API ごとに違いが現れる入力を[実例](../examples/README.ja.md)で検査します。

実装の内部でだけ使う宣言は `private` にします。非公開宣言の公理依存も[監査](../tools/WeblibAudit.lean)の対象です。根拠となる宣言の索引を出力できるのは全体監査だけです。索引にはソース位置のある Spec・Impl の公開宣言を載せ、`Weblib` と `Greeting` は除きます。根拠に使う宣言は公開し、完全修飾名で参照します。適合性定理の型には関数と Spec の契約の両方を明記します。
