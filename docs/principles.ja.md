# 設計方針

[Weblib](../README.ja.md) · [English](principles.md) · [ガイド](README.ja.md)

Weblib では規格の条文を Lean の定義に移し、その定義から従う性質を定理として残します。ある規格を理解するために、その規格を実装したプログラムの詳細まで読む必要がないようにするためです。

アプリケーション間で共有する規則の[選定基準](../policy/scope.ja.md)と、文書ごとの着手状況を示す[対象一覧](progress/targets.md)を公開しています。

## 定義どうしの関係

JSON Schema には「二つの値が等しい」と「値がスキーマを満たす」という二つの概念があります。前者は[値の構造](../Spec/JsonSchema/Equality.lean)から、後者は[各キーワードの意味](../Spec/JsonSchema/Schema.lean)から定めます。

[`Value.equivalent_iff`](../Spec/JsonSchema/Invariance.lean) はこの二つを結びます。正規化済みのどのスキーマでも合否が一致することと、二つの値が等価であることは同値です。片方の値だけを受け入れるスキーマが存在するなら、`const` 一つでも区別できます。

## 規格が許す選択

JSON-RPC のバッチに同じ ID の要求が 2 件あれば応答も 2 件必要です。[§6](https://www.jsonrpc.org/specification#batch) は順番を自由にしています。集合では重複が消え、リストの等式では順番まで決まります。そこで規格の定義には順列を使います。

構文、比較、利用時の判断も分けます。`x://a:65536/` は [RFC 3986 の構文](../Spec/Uri/Authority.lean)に合いますが、[`Contact.port_bound`](../Spec/Uri/Access.lean) により、モデルのどの `TcpPolicy` でも TCP 接続の条件を満たしません。正規化にはスキームの規則を、接続の判断には名前解決の結果とアクセス方針を渡します。[同じ入力の例](../examples/Uri.lean)で境界を確認できます。

## 状態を持つプロトコル

同じメッセージでも、状態が変わると求められる応答が変わることがあります。プロトコルのモデルでは、参加者、初期状態、許される遷移を定めます。外部から何が観測でき、履歴に何が残るかも明示します。

今後の対象である [OAuth 2.0 §4.1.2](https://www.rfc-editor.org/rfc/rfc6749.html#section-4.1.2) を例に取ります。認可コードを引き換えた後、認可サーバーは同じコードの再使用を拒否する義務があります。そのコードで発行済みのトークンを可能な場合に失効させることは、別の推奨事項です。要求の内容だけを見ても、初回と再使用は区別できません。

逐次実行を前提にした証明を並行処理にも適用するには、状態の読み書きについて別途根拠が要ります。時刻、通信路、外部の暗号処理に置く仮定は定理や解説に明記します。安全性を主張する場合は脅威モデルも必要です。仕様への適合性の証明と、テストで観測した結果は分けて報告します。

## 仕様と実装の関係

実装の正しさを述べるときは、対象の関数と入力の範囲を明示します。たとえば JSON Schema の判定器には、受理した値が条件を満たすことと、条件を満たす値を必ず受理することの両方を求めます。

```lean
import JsonSchema
open JsonSchema

example (test : Schema → Value → Bool) :
    Conforms test ↔ ∀ s v, test s v = true ↔ s.Satisfies v :=
  Iff.rfl
```

ここで対象にしているのは正規化済みの `Schema` と `Value` です。テキストの読み取りや文書の正規化にはそれぞれ別の条件があります。[参照実装](jsonschema/implementation.ja.md)では各段階の証明範囲を示しています。

## リポジトリの構成

JSON-RPC のバッチ処理を例に、各ディレクトリの役割を示します。

| 場所 | バッチの例 |
| --- | --- |
| [Spec](../Spec/JsonRpc/) | [`Protocol.Batch`](../Spec/JsonRpc/Batch/Defs.lean) が許す応答と [`Batch.ids`](../Spec/JsonRpc/Batch/Permutation.lean) が保証する ID の出現回数 |
| [Decide](../Decide/JsonRpcDecide/) | [`Request.decode_correct`](../Decide/JsonRpcDecide/Codec/Correctness.lean) が要求・応答復号の双方向同値（`↔`）を証明 |
| [examples](../examples/JsonRpcServer/) | [入力順に処理するサンプルサーバー](../examples/JsonRpcServer/Server/Dispatch.lean)と[片方向の適合性証明](../examples/JsonRpcServer/Conformance.lean) |
| [Interop](../Interop/JsonRpc/) | 生成したバッチについて、逐次サーバーの応答を[独立に書いた状態遷移モデル](../Interop/JsonRpc/store.mjs)と比較（`Interop %` 非計上） |

新しい規格は `Spec/` だけで始められます。規格で決まる[エスケープ](../Spec/JsonPointer/Token.lean)のような計算もここに置けます。`↔` 決定手続きや外部実装との照合を用意したときに `Decide/` と `Interop/` を加えます。

[定理のレビューと公理の監査](../CONTRIBUTING.ja.md)
