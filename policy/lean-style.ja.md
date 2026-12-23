# Lean 4 コーディング・API・命名規約

[規範ポリシー体系](README.ja.md) · [English](lean-style.md) · [アーキテクチャと信頼境界](trust.ja.md) · [条文の移植ガイド](../docs/standards/porting.ja.md) · [型の選び方](../docs/standards/reuse.ja.md)

Weblib は多数の Web 標準を横断して定理を組み合わせられる一貫したライブラリを目指しています。機械検査が保証する `[論理的保証]` と、仕様の読みやすさ・合成しやすさを保つための `[構造整理則]` を区別した上で、以下のモジュール配置・命名・docstring・型設計・公開範囲の規約に従ってください。

## モジュール配置と登録規約

| レイヤー | ファイル配置 | Lake・監査への登録手順 |
| --- | --- | --- |
| **形式仕様（`Spec/`）** | `Spec/<Subject>.lean`（入口モジュール）および必要に応じた `Spec/<Subject>/*.lean` | [`lakefile.toml`](../lakefile.toml) に `name = "<Subject>"`・`srcDir = "Spec"` の `[[lean_lib]]` を追加し、[`Weblib.lean`](../Weblib.lean) に `import <Subject>` を追加する |
| **決定手続き（`Decide/`）** | `Decide/<Subject>Decide.lean`（入口モジュール）および必要に応じた `Decide/<Subject>Decide/*.lean`（共有補助は `Decide/JsonData/` のように独立させる） | [`lakefile.toml`](../lakefile.toml) に `name = "<Subject>Decide"`・`srcDir = "Decide"` の `[[lean_lib]]` を追加し、[`WeblibDecide.lean`](../WeblibDecide.lean) に `import <Subject>Decide` を追加する（[`tools/AuditAll.lean`](../tools/AuditAll.lean) 経由で監査） |
| **仕様アンブレラ（`Weblib.lean`）** | リポジトリ直下の [`Weblib.lean`](../Weblib.lean)（`roots = []`, `globs = ["Weblib"]`） | `Spec` の理論のみを import する。`Decide`・`examples`・`Interop` を import してはならず、利用側が独自の `Weblib.*` 名前空間を使えるよう `Weblib.*` サブモジュールを予約してはならない |
| **決定手続きアンブレラ（`WeblibDecide.lean`）** | リポジトリ直下の [`WeblibDecide.lean`](../WeblibDecide.lean)（`roots = []`, `globs = ["WeblibDecide"]`） | `#eval` 利用者および `tools/AuditAll.lean` のために `Weblib` と全 `<Subject>Decide` ライブラリを import する |
| **実例（`examples/`）** | `examples/<Subject>.lean` または `examples/<Subject>/*.lean` | `lake test -- proofs` が自動走査してコンパイル検査する（本体を Lean 単体で使えるよう分離した `examples/Mathlib/` のみ除外）。1 つの裁量を選んだ応用実装（`JsonRpcServer` など）や CLI バイナリは `lakefile.toml` にターゲットを登録する |
| **外部照合（`Interop/`）** | `Interop/<Subject>/` の `check.sh`、`peer.nix`、比較コード・生成器 | [`tools/WeblibTest.lean`](../tools/WeblibTest.lean) が自動検出する。Lean 製のテストドライバは `lakefile.toml` に `[[lean_exe]]` を登録する |

新しい規格は `Spec` だけで着手できます。各層の監査の入口から、import だけのファイルも含めて全モジュールに到達できるようにします。読み込み漏れがあると `lake test -- proofs` は失敗し、証拠インデックスを生成できません。

## 名前空間と命名規約

名前空間・型・関数・定理の識別子はすべて簡潔な英語で命名します（MUST）。

- **`UpperCamelCase`**: 名前空間（`namespace JsonPointer`）、型、構造体、帰納的関係、`Prop` 値の述語・契約（`Syntax`, `Valid`, `Step`, `Selects`, `Conforms`）。
- 実行可能な関数と判定手続きには `lowerCamelCase` を使います（`parse`、`decode`、`isValid`）。
- 定理では対象の識別子の大文字・小文字を保ち、性質を表す語を `_` でつなぎます（`isValid_iff`、`selects_append_iff`、`request_unique`）。名前空間の中では `Selects.unique` のように書けます。

規格をまたいで見通しよく再利用できるよう、Weblib で確立している語彙を踏襲してください。

| 概念 | 標準的な命名パターン | Weblib 内の具体例 |
| --- | --- | --- |
| 表層構文・ワイヤー上の綴り | `Syntax`, `Shape`, `Grammatical`, `Wire` | `JsonPointer.Syntax`, `FullDate.Shape`, `JsonText.Grammatical` |
| 文法の導出・読み取り関係 | `Derives`, `Accepts`, `Reads`, `Compiles` | `Abnf.Derives`, `Abnf.Accepts`, `Abnf.Source.Reads` |
| 意味制約を含めた妥当性 | `Valid` | `Utf8.Valid`, `FullDate.Valid` |
| 意味関係・評価・状態遷移 | `Represents`, `Selects`, `Resolves`, `Normalizes`, `Interprets`, `Advances`, `Judgment`, `Satisfies` | `FullDate.Represents`, `JsonPointer.Selects`, `Uri.Resolves`, `Sse.Interprets`, `Schema.Satisfies` |
| アプリケーション契約 | `Conforms`, `Compliant`, `ExactParser`, `Implements` | `JsonSchema.Conforms`, `JsonRpc.Compliant`, `JsonText.ExactParser` |
| `Bool` を返す判定関数 | `is<Concept>` または `validate` | `FullDate.isValid`, `JsonPointer.isPointer`, `Uuid.isUuid` |
| 実行可能な変換・処理関数 | `parse`, `parseBytes`, `decode`, `encode`, `render`, `normalize`, `feed`, `read` | `JsonPointer.encode`, `JsonText.parseBytes`, `Sse.Parser.feed` |
| 計算と仕様の同値定理 | `<fn>_iff`（`fn x = ... ↔ SpecRelation x ...`） | `FullDate.isValid_iff`, `Utf8.validate_iff`, `Sse.read_iff`, `Uri.resolve_iff` |
| 関係の決定性・一意性 | `<Relation>.unique` または `unique` | `JsonPointer.Selects.unique`, `FullDate.unique`, `Sse.Interprets.unique` |
| プロファイル選択の網羅同値 | `<fn>_possible`（`(∃ profile, fn profile x = y) ↔ SpecRelation x y`） | `Http.Limits.release_possible`, `Http.ContentType.present_possible` |
| 代数的性質・合成・不変量 | `*_roundtrip`, `*_append`, `*_chunks`, `*_invariant`, `equivalent_iff` | `fragment_roundtrip`, `selects_append_iff`, `chunk_invariant`, `Value.equivalent_iff` |

`Decide/<Subject>Decide.lean` で `Spec/<Subject>.lean` に対応する決定手続きを提供する際は、対象の主名前空間（`namespace Sse` や `namespace JsonText` など）を開くか、名前衝突を避ける必要がある場合は明確なサブ名前空間を用います。

## Docstring と原典引用の規約

1. **モジュール先頭の解説（`/-! ... -/`）。** 各分野の入口となる `Spec/<Subject>.lean` と `Decide/<Subject>Decide.lean` の先頭には、以下を明記した `/-! ... -/` モジュール docstring を置かなければなりません（MUST）。
   - 対象の規格名、固定した版、および扱う節・条項の範囲（例：`RFC 6901 §§3–7`、`RFC 3339 §§5.6–5.7`）
   - 入口となる主要な定義・定理の名前
   - 意図的に対象外とした境界条件（例：エスケープ解除後の Unicode 文字列を入力とすること、通信やリソース上限を含まないことなど）
2. **宣言ごとの docstring（`/-- ... -/`）。** 公開する仕様定義、自明でない計算関数、および境界条件を表す主要な定理には、対応する条項番号（`§4`、`§7` など）、境界ケースの扱い（重複キー、配列末尾の `-`、先頭 BOM、EOF での途中切れなど）、および表現上の前提を記した `/-- ... -/` docstring を添えることを推奨します（SHOULD）。
3. **規範語（Modality）の区別。** 原典の `MUST`（必須・妥当性条件）、`SHOULD`（推奨）、`MAY`（実装裁量）は型定義と docstring の双方で明確に区別し、任意の推奨事項を基本構文の受理条件に混ぜ込んではなりません。

```lean
import JsonPointer

/-!
# JSON Pointer syntax
RFC 6901 (April 2013), §§3–4. `PointerExample.isPointer` checks syntax before lookup.
-/

namespace PointerExample

/-- RFC 6901 (April 2013), §§3–4. A reader checks a decoded string.
The empty string denotes the root. `/01` is valid even when array lookup would fail. -/
def isPointer (s : String) : Bool := JsonPointer.isPointer s

end PointerExample
```

## 型設計と仕様記述の原則

- **`[構造整理則]` 原典が区別するケースを型変換で潰さない。** Lean や `Std` の型を採用する前に、条文が区別する二つの入力を選んで違いが保たれるか確かめます。
  - キーの順序や重複メンバーの有無が意味を持つ段階（JSON の構文木や JSON Pointer のオブジェクト選択など）では、重複を潰すマップ（`Std.TreeMap` や `Lean.Json.obj`）ではなく `List (α × β)` を保持します。
  - 汎用 URI のポートは [`Option String`](../Spec/Uri/Authority.lean) などで、指定なし、空文字、`080`、`80` を区別します。`Nat` に変換すると先頭のゼロが失われます。RFC 3986 §3.2.3 は `65536` も許すため、`UInt16` の範囲制約は接続先やアクセス方針の判定時に課します。
  - JSON 文字列中の単独サロゲートは Unicode スカラー値への復号が成功するまで保持し、JSON-RPC のバッチ応答のように要素の重複回数を保ったまま順序変更を許す仕様には集合（`Set`）やリスト等号ではなく順列（`List.Perm`）を使います。
- **`[構造整理則]` 構文・意味・利用方針の分離。** 表層の文法、意味的な解釈、正規化、アプリケーション固有の受理判断を一つの巨大なパーサーに押し込めず、独立した定義として切り分けて定理で結びます。
- **`[論理的保証]`・`[構造整理則]` プロトコル型への接続と、孤立した `Bool` フラグ論理式の禁止。** インベントリから参照する `Spec` の定義はすべて当該文書の `modules`（または推移的な `uses`）に属さなければならず（機械検査）、かつ未解釈の `Bool` フラグ群のみを引数にとる述語（`(a b : Bool) → Prop` の類）やダミー引数ではなく、実際のプロトコル表現型（バイト列、文法、URI 成分、メッセージ、フィールド、状態遷移など）を拘束します。UI の確認画面・運用ログ体制・管理手続などプロトコル型に乗らない散文は、形式だけの恒真述語を捏造せずインベントリ上で `exclude` に分類してください。
- **`[構造整理則]` 実装に依存しない `Spec/` と、規格が許す裁量の保持。** 仕様の中核は帰納的命題や `Prop` 値の関係（`Selects`, `Resolves`, `Interprets`）として記述し、あらゆる準拠実装に対して適合性を証明できるようにします。原典がエラー回復・順序・拡張の扱いを未規定または実装裁量としている箇所で、単一の厳格なプロファイルを `Spec` の主契約として決め打ちしてはなりません。`Decide/` ではプロファイルを明示パラメータ化（または `*_possible` 定理で全選択肢との `↔` を証明）し、単一の戦略に固定した応用実装（逐次 JSON-RPC サーバーなど）は `examples/` に配置します。`Abnf.codec` やエスケープ関数など規格自身が定める決定的な構文変換は、関係定義との同値定理（`*_iff`）とともに `Spec/` に置いて構いません。
- **`[論理的保証]` `decisions` における双方向同値定理（`↔`）。** `standards/inventory/<id>.json` の `decisions` に登録する各エントリ `(function, spec, iff)` は、空虚または未参照の `Prop` 仮定を持たない `LHS ↔ RHS` を結論とし、片辺に `function`、他辺に `Decide/` の定数を含まない純粋な `Spec/` 契約 `spec` を分離した定理でなければなりません。片方向の含意（`→`）は拒否されるため、`Spec` より強い決定手続きが緩い `Spec` を外部照合から隠すことはできません。

## 公開 API の安定性と `private` 宣言の扱い

- **利用側との互換性維持。** 公開している宣言名、引数順、トップレベルの import 構成は可能な限り互換に保ちます。既存の `Spec` の型や意味を変更する前には必ず `lake exe progress dependents <id>` を実行し、`Spec/`・`Decide/`・`examples/`・`Interop/` 全体への影響を確認した上で、公開 API の境界を検査する識別例を `examples/` に残します。
- **破壊的変更。** 意図的に互換性を変える場合は、理由と変更前後の移行例を PR に記載し、利用側のコード、文書、棚卸しで参照する宣言を一緒に更新します。
- **`private` 宣言と証拠インデックスの連動。**
  - [`tools/WeblibAudit.lean`](../tools/WeblibAudit.lean) は、`private` 宣言を含む監査対象モジュール内の**すべての宣言**に対して推移的な公理監査を行います。
  - 一方で、`WeblibAudit.lean` が `lake exe progress` 向けに書き出す **`WEBLIB_EVIDENCE` シンボル一覧からは `private` 宣言（`isPrivateName decl`）および `examples/` モジュールが除外**されます。
  - したがって、`standards/inventory/<id>.json` から参照される宣言（`spec`・`decisions`・`divergences`）はすべて `Spec/` または `Decide/` の非 `private`（公開）宣言でなければならず、逆に外部の利用者に公開しない証明用の補助補題や内部関数には `private` を付けて名前空間を清潔に保つことを推奨します。

## コンパイラ警告とビルトイン Linter

- [`lakefile.toml`](../lakefile.toml) では `warningAsError = true` とともに Lean 標準の linter（`linter.unusedVariables`、`linter.unusedSimpArgs`、`linter.unnecessarySimpa`、`linter.redundantVisibility` および既定の非推奨・構文衛生チェック）を有効化しています。`Spec`・`Decide`・`examples`・`Interop`・`tools` のすべてのターゲットは警告ゼロでコンパイルを通過しなければなりません（MUST）。
- 外部照合の入力生成器と引用関係の検査では、[共通スクリプト](../tools/run-lean.sh)から `lean --run` を呼びます。`lake env` だけでは Lake のコンパイラ設定が反映されないため、既定値と異なる設定をこのスクリプトにも指定します。
- `linter.missingDocs` はパッケージ全体では強制せず段階的・選択的な適用（必要に応じてモジュール単位で `set_option linter.missingDocs true` を指定）としています。これにより、自明な橋渡し定理やコンストラクタに形式的な定型文を強制せず、モジュール先頭の `/-! ... -/` と主要な公開契約に原典引用付きの密度の高い docstring を集中させます。
