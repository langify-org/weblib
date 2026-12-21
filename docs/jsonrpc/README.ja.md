# JSON-RPC 2.0

[Weblib](../../README.ja.md) · [English](README.md) · [設計判断](design.ja.md) · [参照実装](implementation.ja.md)

**どんなときに応答が一つも返らないか。** [§4.1](https://www.jsonrpc.org/specification#notification) と [§6](https://www.jsonrpc.org/specification#batch) を合わせると、一件の通知か、通知だけを含む空でないバッチのときに限る。

```lean
import JsonRpc
open JsonRpc

example {api : Methods} {server : Option Lean.Json → Option Lean.Json}
    (h : Compliant api server) (input : Option Lean.Json) :
    server input = none ↔ Protocol.notificationsOnly input :=
  h.silent input
```

[`Protocol.Exchange`](../../JsonRpc/Server/Defs.lean) は、メソッドの契約 `api` の下で、入力と応答のどの組が許されるかを表す。`Compliant` は全入力でこの関係が成り立つこと。上の[定理](../../JsonRpc/Server/Laws.lean)は、サーバーの実行手順を知らなくても使える。

| 入力 | 許される応答 |
| --- | --- |
| `{"jsonrpc":"2.0","method":"ping"}` | 通知なので応答なし |
| `{"jsonrpc":"2.0","method":"ping","id":null}` | `id` が `null` の応答 |
| `{}` または `[]` | エラー `-32600`。ID がなくても通知にはならない |
| パース失敗 | エラー `-32700` |

## 条文から読む

| [原典](https://www.jsonrpc.org/specification) | Lean の定義 | そこから従うこと |
| --- | --- | --- |
| §4 Request、§4.1 Notification | [`Spec.request`](../../JsonRpc/Request.lean) | `request_unique`。同じ入力の解釈は高々一つ |
| §5 Response、§5.1 Error | [`Spec.response`](../../JsonRpc/Response.lean) | `response_unique`。結果とエラーは排他的で、応答の解釈は高々一つ |
| §6 Batch | [`Protocol.Batch`](../../JsonRpc/Batch/Defs.lean) | [`Batch.permute` と `Batch.ids`](../../JsonRpc/Batch/Permutation.lean)。順序を変えても ID の重複度は保たれる |
| §8 Extensions | [`Methods.permits`](../../JsonRpc/Extensions.lean) | [拡張を差し替える条件](../../JsonRpc/Server/Extensions.lean) |

[`Compliant.correlated`](../../JsonRpc/Server/Laws.lean) は、ID 付きの単独の要求に、同じ ID と契約に沿った結果が返ることを保証する。何を正しい結果とするかは呼び出すメソッドによる。[Ping](../../examples/JsonRpc/Ping.lean) は「引数を省略した ping は pong を返す」という契約を先に決める例だ。

## 証明の範囲

入力の `none` はパース失敗、出力の `none` は無応答。JSON の `null` は両側で値として扱う。出発点は [`Lean.Json` に変換した後](../json/README.ja.md)で、数値 ID は `JsonNumber` の表現まで保つ。元のバイト列、パーサーの正しさ、ネットワーク上の配送はこの関係の外にある。

無応答でも状態は変わりうる。`Exchange` が制約するのは入力と応答の対応で、実行順序や状態遷移については別の主張が要る。[参照実装](implementation.ja.md)で、通知による書き込みが次の応答を変える例と、その証明の前提を読める。
