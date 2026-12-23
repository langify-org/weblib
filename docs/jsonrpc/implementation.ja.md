# JSON-RPC の参照実装

[ドキュメント](../README.ja.md) · [仕様](README.ja.md) · [English](implementation.md)

[仕様](README.ja.md)のバッチ応答は順不同。参照実装は入力順に処理し、同じ順序で応答を返す。この違いが [`Protocol.Batch.ids`](../../Spec/JsonRpc/Batch/Permutation.lean) の順列と [`Semantics.Batch.ids`](../../examples/JsonRpcServer/Server/Laws.lean) の等式に現れる。

## 通知による状態の更新

[実行例](../../examples/JsonRpc/Store.lean)をリポジトリのルートで動かす。

```sh
lake build JsonRpcServer
lake exe store <<'JSON'
[
  {"jsonrpc":"2.0","method":"put","params":["hello"]},
  {"jsonrpc":"2.0","method":"get","id":7}
]
JSON
```

```json
[{"id":7,"jsonrpc":"2.0","result":"hello"}]
```

`put` は通知なので応答を返さない。次の `get` からは書き込んだ値が見える。状態の寿命はこの文書一つ分。

## 状態を持たないハンドラを書く

| 用途 | import |
| --- | --- |
| 規格と定理 | `JsonRpc` |
| コーデックと同値性（`↔`） | `JsonRpcDecide` |
| 逐次サンプルサーバーと適合性証明 | `JsonRpcServer` |

```lean
import JsonRpcServer
open JsonRpc

def ping : Handler Id := fun call =>
  match call.method, call.params with
  | "ping", none => .ok (.str "pong")
  | "ping", _ => .error .invalidParams
  | _, _ => .error .methodNotFound

#eval serve ping r#"{"jsonrpc":"2.0","id":null,"method":"ping"}"#
#eval serve ping r#"{"jsonrpc":"2.0","method":"ping"}"#
```

最初の要求は ID が `null`。次の通知は ID がなく、返り値は `none`。この場合は何も送信しない。

[Ping の証明](../../examples/JsonRpc/Ping.lean)では、このハンドラに期待する結果を `api` で独立に定義している。

## 各定理が扱う範囲

- [コーデック](../../Decide/JsonRpcDecide/Codec/Correctness.lean)は要求と応答のデコードがフィールドの条件と同値（`↔`）であることを示す。
- [`Server.compliant`](../../examples/JsonRpcServer/Conformance.lean) は純粋なハンドラの結果から作った契約に対して `Server.run` の適合性を示す。参照実装は `rpc.` 拡張を持たず、予約名への要求には −32601 を返す。
- [`serveIO_correct`](../../examples/JsonRpcServer/Server/IO.lean) は一つの実行履歴で状態遷移と出力の両方を説明する。`IO.Error` は呼び出しごとに捕捉し、状態を巻き戻さず次へ進む。
- [`serveIO_conforms`](../../examples/JsonRpcServer/Conformance.lean) はその実行から規格が許す応答を取り出し、出力文字列との対応を [`Printed`](../../examples/JsonRpcServer/Wire/Printed.lean) で示す。拡張の差し替えに関する一般定理は許される応答を扱い、副作用の同一性までは主張しない。

`serveIO_conforms` の入力は `(Lean.Json.parse wire).toOption` で、契約はハンドラが何らかの状態で返しうる結果から作る。たとえばこの定理だけでは `put` の直後の `get` が同じ値を返すことまでは言えない。その性質には [Store](../../examples/JsonRpc/Store.lean) の状態に関する証明が要る。

規格の解釈と Lean の定義との対応は人が確認する。Lean の IO モデル、JSON パーサー、フィールド検索、文字列のエスケープ、整数の表示に依存する。[出力規則](../../examples/JsonRpcServer/Wire/Render.lean)の証明は、再パースによる往復性を含まない。メソッドの業務仕様、外部処理の停止性、ネイティブ実行、通信と配送は保証の範囲外。

## 検証

```sh
lake build JsonRpcServer
lake env lean --stdin <<'LEAN'
import JsonRpcServer
#print axioms JsonRpc.Protocol.Batch.ids
#print axioms JsonRpc.Server.compliant
#print axioms JsonRpc.serveIO_conforms
#print axioms JsonRpc.serveIO_correct
LEAN
lake test -- JsonRpc
```

[外部照合と再現方法](../../Interop/README.ja.md) · [旧パッケージからの移行](migration.ja.md)
