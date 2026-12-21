# JSON-RPC 2.0

[ドキュメント](../README.ja.md) · [English](README.md) · [設計判断](design.ja.md) · [参照実装](implementation.ja.md)

JSON-RPC はメソッド名と引数を JSON で送り、結果やエラーを受け取るための規格だ。次の 2 件では `id` の有無だけが違う。

```json
[
  {"jsonrpc":"2.0","method":"ping"},
  {"jsonrpc":"2.0","method":"ping","id":null}
]
```

1 件目は [通知 (§4.1)](https://www.jsonrpc.org/specification#notification) なので応答しない。2 件目には `id: null` で応答する。[バッチ (§6)](https://www.jsonrpc.org/specification#batch) への応答は 1 件でも配列になる。たとえば [Ping](../../examples/JsonRpc/Ping.lean) の契約なら次の結果になる。

```json
[{"jsonrpc":"2.0","id":null,"result":"pong"}]
```

## 入力と応答の関係

| 入力 | 許される応答 |
| --- | --- |
| `{"jsonrpc":"2.0","method":"ping"}` | 通知なので応答なし |
| `{"jsonrpc":"2.0","method":"ping","id":null}` | `id` が `null` の応答 |
| `{}` または `[]` | エラー `-32600`。ID がなくても通知にはならない |
| パース失敗 | エラー `-32700` |

[`Protocol.Exchange`](../../Spec/JsonRpc/Server/Defs.lean) は、ある入力と応答の組がメソッドの契約 `api` の下で許されることを表す。`api` が決めるのは各呼び出しに許される結果やエラーだ。

`Compliant api server` は **どの入力についても** `Protocol.Exchange api input (server input)` が成り立つという命題だ。これを仮定するとサーバーが応答しない条件を次のように書ける。

```lean
import JsonRpc
open JsonRpc

example {api : Methods} {server : Option Lean.Json → Option Lean.Json}
    (h : Compliant api server) (input : Option Lean.Json) :
    server input = none ↔ Protocol.notificationsOnly input :=
  h.silent input
```

`h` は証明の前提だ。`h.silent` は [`Exchange.silent`](../../Spec/JsonRpc/Server/Laws.lean) をその入力に適用する。`notificationsOnly` は単独の通知と、すべての要素が通知である空でないバッチを表す。

## 条文から読む

| [原典](https://www.jsonrpc.org/specification) | Lean の定義 | そこから従うこと |
| --- | --- | --- |
| §4 Request、§4.1 Notification | [`Spec.request`](../../Spec/JsonRpc/Request.lean) | `request_unique`。同じ入力の解釈は高々一つ |
| §5 Response、§5.1 Error | [`Spec.response`](../../Spec/JsonRpc/Response.lean) | `response_unique`。結果とエラーは排他的で、応答の解釈は高々一つ |
| §6 Batch | [`Protocol.Batch`](../../Spec/JsonRpc/Batch/Defs.lean) | [`Batch.permute` と `Batch.ids`](../../Spec/JsonRpc/Batch/Permutation.lean)。順序を変えても ID の重複度は保たれる |
| §8 Extensions | [`Methods.permits`](../../Spec/JsonRpc/Extensions.lean) | [拡張を差し替える条件](../../Spec/JsonRpc/Server/Extensions.lean) |

[`Compliant.correlated`](../../Spec/JsonRpc/Server/Laws.lean) は、ID 付きの単独の要求に、同じ ID と契約に沿った結果が返ることを保証する。何を正しい結果とするかは呼び出すメソッドによる。[Ping](../../examples/JsonRpc/Ping.lean) は「引数を省略した ping は pong を返す」という契約を先に決める例だ。

## 文字列を受け取るとき

[JSON の受信方針](../json/README.ja.md)を共有するので、`readInput` は次の三つを区別する。`readInput_iff` は正確なパーサーを使ったときの入力の意味を保証する。

| 入力 | `readInput` | 意味 |
| --- | --- | --- |
| `{` | `some none` | 文法違反。`TextExchange.parse_error` により `-32700` |
| `{"id":1,"id":2}` | `none` | 文法に合うが受信方針の範囲外。エラー番号は定めない |
| `null` | `some (some .null)` | JSON の値を得る。要求の形に合わず `-32600` |

外側の `Option` はこの受信方針で扱えるかどうかを示す。内側の `Option` が `Exchange` に渡す入力で、`none` は構文解析の失敗を表す。応答側の `none` は無応答だ。

[`Protocol.TextExchange api s reply`](../../Spec/JsonRpc/FromText.lean) は、入力テキスト `s` と応答の有無・内容を結ぶ。`TextExchange.silent` は無応答の条件を、`TextExchange.correlated` は単独の要求と応答の ID が一致し、結果が契約に従うことを保証する。

[§4](https://www.jsonrpc.org/specification#request_object) の ID の推奨条件は `RequestId.Recommended` に分けた。`null` や小数部のある数も ID として表現できる。Weblib は数値 ID の `JsonNumber` 表現も保つため、`1` と `1.0` を区別する。これは Weblib 側で強めた条件だ。`decimal_exact` は数値の保存、`number_denotes` は任意の `JsonNumber` に対応するテキストの存在を示す。元の字面の一致までは要求しない。

## 証明の範囲

[`Compliant.textExchange`](../../Spec/JsonRpc/FromText.lean) は、正確なパーサー、入力の解釈、応答の意味を保つ出力を前提にサーバーの証明をテキストへ持ち上げる。既存のサーバーで使う `Lean.Json.parse` と出力関係 `Printed` がこの前提を満たすことや、ネットワーク上の配送は未証明。

無応答でも状態は変わりうる。`Exchange` が制約するのは入力と応答の対応で、実行順序や状態遷移については別の主張が要る。[参照実装](implementation.ja.md)で、通知による書き込みが次の応答を変える例と、その証明の前提を読める。
