# Lean 4 コーディング・API・命名規約

[規範ポリシー体系](README.ja.md) · [English](lean-style.md) · [アーキテクチャと信頼境界](trust.ja.md) · [条文の移植ガイド](../docs/standards/porting.ja.md) · [型の選び方](../docs/standards/reuse.ja.md)

Weblib は多数の Web 標準を横断して定理を組み合わせられる一貫したライブラリを目指しています。定義どうしが自然に合成でき、監査ツールからの追跡性を損なわないよう、コントリビューターは以下のモジュール配置・命名・docstring・型設計・公開範囲の規約に従わなければなりません（MUST）。

## モジュール配置と登録規約

| レイヤー | ファイル配置 | Lake・監査への登録手順 |
| --- | --- | --- |
| **形式仕様（`Spec/`）** | `Spec/<Subject>.lean`（入口モジュール）および必要に応じた `Spec/<Subject>/*.lean` | [`lakefile.toml`](../lakefile.toml) に `name = "<Subject>"`・`srcDir = "Spec"` の `[[lean_lib]]` を追加し、[`Weblib.lean`](../Weblib.lean) に `import <Subject>` を追加する |
| **参照実装（`Impl/`）** | `Impl/<Subject>Lean.lean`（入口モジュール）および必要に応じた `Impl/<Subject>Lean/*.lean`（複数の実装で共有する補助ライブラリは `Impl/JsonData/` のように独立させる） | [`lakefile.toml`](../lakefile.toml) に `name = "<Subject>Lean"`・`srcDir = "Impl"` の `[[lean_lib]]` を追加し、[`tools/AuditAll.lean`](../tools/AuditAll.lean) に `import <Subject>Lean` を追加する |
| **総合入口（`Weblib.lean`）** | リポジトリ直下の [`Weblib.lean`](../Weblib.lean)（`roots = []`, `globs = ["Weblib"]`） | `Spec` の理論のみを import する。`Impl`・`examples`・`Interop` を import してはならず、また利用側プロジェクトが独自の `Weblib.*` 名前空間を使えるよう `Weblib.*` サブモジュールを作って予約してはならない |
| **実例（`examples/`）** | `examples/<Subject>.lean` または `examples/<Subject>/*.lean` | `lake test -- proofs` が自動走査してコンパイル検査する（本体を Lean 単体で使えるよう分離した `examples/Mathlib/` のみ除外）。実行バイナリは `lakefile.toml` に `[[lean_exe]]` を登録する |
| **外部照合（`Interop/`）** | `Interop/<Subject>/check.sh` と比較コード・生成器 | [`tools/WeblibTest.lean`](../tools/WeblibTest.lean) が自動検出する。Lean 製のテストドライバは `lakefile.toml` に `[[lean_exe]]` を登録する |

新しい規格は `Spec` だけで着手して構いません（MAY）。`Impl` ライブラリを追加する場合は、必ず [`tools/AuditAll.lean`](../tools/AuditAll.lean) に `import <Subject>Lean` を登録しなければなりません（MUST）。登録を忘れると `lake test -- proofs` による公理監査が行われず、[`standards/inventory/`](../standards/inventory/) から参照する証拠シンボルも生成されません。

## 名前空間と命名規約

名前空間・型・関数・定理の識別子はすべて簡潔な英語で命名します（MUST）。

- **`UpperCamelCase`**: 名前空間（`namespace JsonPointer`）、型、構造体、帰納的関係、`Prop` 値の述語・契約（`Syntax`, `Valid`, `Step`, `Selects`, `Conforms`）。
- **`lowerCamelCase`**: 実行可能な関数、判定手続き、および定理（`parse`, `decode`, `isValid`, `validate_iff`, `selects_append_iff`）。

規格をまたいで見通しよく再利用できるよう、Weblib で確立している語彙を踏襲してください。

| 概念 | 標準的な命名パターン | Weblib 内の具体例 |
| --- | --- | --- |
| 表層構文・ワイヤー上の綴り | `Syntax`, `Shape`, `Grammatical`, `Wire` | `JsonPointer.Syntax`, `FullDate.Shape`, `JsonText.Grammatical` |
| 文法の導出・読み取り関係 | `Derives`, `Accepts`, `Reads`, `Compiles` | `Abnf.Derives`, `Abnf.Accepts`, `Abnf.Source.Reads` |
| 意味制約を含めた妥当性 | `Valid` | `Utf8.Valid`, `FullDate.Valid` |
| 意味関係・評価・状態遷移 | `Represents`, `Selects`, `Resolves`, `Normalizes`, `Interprets`, `Advances`, `Judgment`, `Satisfies` | `FullDate.Represents`, `JsonPointer.Selects`, `Uri.Resolves`, `Sse.Interprets`, `Schema.Satisfies` |
| 実装が満たすべき契約 | `Conforms`, `Compliant`, `ExactParser`, `Implements` | `JsonSchema.Conforms`, `JsonRpc.Compliant`, `JsonText.ExactParser` |
| `Bool` を返す判定関数 | `is<Concept>` または `validate` | `FullDate.isValid`, `JsonPointer.isPointer`, `Uuid.isUuid` |
| 実行可能な変換・処理関数 | `parse`, `parseBytes`, `decode`, `encode`, `render`, `normalize`, `feed`, `read` | `JsonPointer.encode`, `JsonText.parseBytes`, `Sse.Parser.feed` |
| 計算と仕様の同値定理 | `<fn>_iff`（`fn x = ... ↔ SpecRelation x ...`） | `FullDate.isValid_iff`, `Utf8.validate_iff`, `Sse.read_iff`, `Uri.resolve_iff` |
| 関係の決定性・一意性 | `<Relation>.unique` または `unique` | `JsonPointer.Selects.unique`, `FullDate.unique`, `Sse.Interprets.unique` |
| 契約への適合性定理 | `<fn>_conforms`, `<Subject>.compliant`, `<fn>_exact` | `Schema.validate_conforms`, `Server.compliant`, `JsonText.parse_exact` |
| 代数的性質・合成・不変量 | `*_roundtrip`, `*_append`, `*_chunks`, `*_invariant`, `equivalent_iff` | `fragment_roundtrip`, `selects_append_iff`, `chunk_invariant`, `Value.equivalent_iff` |

`Impl/<Subject>Lean.lean` で `Spec/<Subject>.lean` に対応する参照実装を提供する際は、対象の主名前空間（`namespace Sse` や `namespace JsonText` など）を開くか、名前衝突を避ける必要がある場合は明確なサブ名前空間を用います。

## Docstring と原典引用の規約

1. **モジュール先頭の解説（`/-! ... -/`）。** 各分野の入口となる `Spec/<Subject>.lean` と `Impl/<Subject>Lean.lean` の先頭には、以下を明記した `/-! ... -/` モジュール docstring を置かなければなりません（MUST）。
   - 対象の規格名、固定した版、および扱う節・条項の範囲（例：`RFC 6901 §§3–7`、`RFC 3339 §§5.6–5.7`）
   - 入口となる主要な定義・定理の名前
   - 意図的に対象外とした境界条件（例：エスケープ解除後の Unicode 文字列を入力とすること、通信やリソース上限を含まないことなど）
2. **宣言ごとの docstring（`/-- ... -/`）。** 公開する仕様定義、自明でない計算関数、および境界条件を表す主要な定理には、対応する条項番号（`§4`、`§7` など）、境界ケースの扱い（重複キー、配列末尾の `-`、先頭 BOM、EOF での途中切れなど）、および表現上の前提を記した `/-- ... -/` docstring を添えることを推奨します（SHOULD）。
3. **規範語（Modality）の区別。** 原典の `MUST`（必須・妥当性条件）、`SHOULD`（推奨）、`MAY`（実装裁量）は型定義と docstring の双方で明確に区別し、任意の推奨事項を基本構文の受理条件に混ぜ込んではなりません。

## 型設計と仕様記述の原則

- **原典が区別するケースを型変換で潰さない。** Lean や `Std` の型を採用する前に、条文が区別する二つの入力を選んで違いが保たれるか確かめます。
  - キーの順序や重複メンバーの有無が意味を持つ段階（JSON の構文木や JSON Pointer のオブジェクト選択など）では、重複を潰すマップ（`Std.TreeMap` や `Lean.Json.obj`）ではなく `List (α × β)` を保持します。
  - 汎用 URI 構文（`RFC 3986 §3.2.3` はポート `65536` を許容する）では元の数字列や上限のない `Nat` を保ち、`UInt16` の範囲制約は接続先やアクセス方針の判定（`TcpPolicy`）で初めて課します。
  - JSON 文字列中の単独サロゲートは Unicode スカラー値への復号が成功するまで保持し、JSON-RPC のバッチ応答のように要素の重複回数を保ったまま順序変更を許す仕様には集合（`Set`）やリスト等号ではなく順列（`List.Perm`）を使います。
- **構文・意味・利用方針の分離。** 表層の文法、意味的な解釈、正規化、アプリケーション固有の受理判断を一つの巨大なパーサーに押し込めず、独立した定義として切り分けて定理で結びます。
- **実装に依存しない `Spec`。** 仕様の中核は帰納的命題や `Prop` 値の関係（`Selects`, `Resolves`, `Interprets`）として記述し、Weblib の `Impl` 以外の実装に対しても適合性を証明できるようにします。エスケープ処理や ABNF の判定器など、規格自体が定める決定的な計算関数は、関係定義との同値定理（`*_iff`）とともに `Spec` に置いて構いません（MAY）。
- **双方向の適合性定理。** `standards/inventory/<id>.json` の操作（`operations`）に登録する適合性定理（`proof`）は、定理の型の中に実行対象の `function` と `Spec` の `contract` の双方を含まなければならず（MUST）、片方向の含意ではなく健全性と完全性の双方向（`↔`）を示すことを原則とします（SHOULD）。

## 公開 API の安定性と `private` 宣言の扱い

- **利用側との互換性維持。** 公開している宣言名、引数順、トップレベルの import 構成は可能な限り互換に保ちます。既存の `Spec` の型や意味を変更する前には必ず `python3 tools/progress dependents <id>` を実行し、`Spec/`・`Impl/`・`examples/`・`Interop/` 全体への影響を確認した上で、公開 API の境界を検査する識別例を `examples/` に残します。
- **`private` 宣言と証拠インデックスの連動。**
  - [`tools/WeblibAudit.lean`](../tools/WeblibAudit.lean) は、`private` 宣言を含む監査対象モジュール内の**すべての宣言**に対して推移的な公理監査を行います。
  - 一方で、`WeblibAudit.lean` が `tools/progress` 向けに書き出す **`WEBLIB_EVIDENCE` シンボル一覧からは `private` 宣言（`isPrivateName decl`）が除外**されます。
  - したがって、`standards/inventory/<id>.json` から参照される宣言（`spec`・`function`・`contract`・`proof`・`candidate`）はすべて非 `private`（公開）でなければならず（MUST）、逆に外部の利用者に公開しない証明用の補助補題や内部関数には `private` を付けて名前空間を清潔に保つことを推奨します（SHOULD）。

## コンパイラ警告とビルトイン Linter

- [`lakefile.toml`](../lakefile.toml) では `warningAsError = true` とともに Lean 標準の linter（`linter.unusedVariables`、`linter.unusedSimpArgs`、`linter.unnecessarySimpa`、`linter.redundantVisibility` および既定の非推奨・構文衛生チェック）を有効化しています。`Spec`・`Impl`・`examples`・`Interop`・`tools` のすべてのターゲットは警告ゼロでコンパイルを通過しなければなりません（MUST）。
- `linter.missingDocs` はパッケージ全体では強制せず段階的・選択的な適用（必要に応じてモジュール単位で `set_option linter.missingDocs true` を指定）としています。これにより、自明な橋渡し定理やコンストラクタに形式的な定型文を強制せず、モジュール先頭の `/-! ... -/` と主要な公開契約に原典引用付きの密度の高い docstring を集中させます。
