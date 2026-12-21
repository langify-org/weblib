# JSON-RPC の参照実装

[ドキュメント](../README.ja.md) · [仕様](README.ja.md) · [English](implementation.md)

この例は値を一つだけ記憶する。通知で値を書き込み、次の呼び出しで読み出すと、通知に応答がなくても処理が実行されたと分かる。

[仕様](README.ja.md)のバッチ応答は順不同。参照実装は入力順に処理し、同じ順序で応答を返す。この違いが [`Protocol.Batch.ids`](../../Spec/JsonRpc/Batch/Permutation.lean) の順列と [`Semantics.Batch.ids`](../../Impl/JsonRpcLean/Server/Laws.lean) の等式に現れる。

## 通知の効果

[実行例](../../examples/JsonRpc/Store.lean)をリポジトリのルートで動かす。

```sh
lake build JsonRpcLean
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
| コーデックと往復性 | `JsonRpcLean.Codec.Laws` |
| 参照サーバーと適合性証明 | `JsonRpcLean` |

```lean
import JsonRpcLean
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

- [コーデック](../../Impl/JsonRpcLean/Codec/Correctness.lean)は要求と応答のデコードがフィールドの条件と同値であることを示す。
- [`Server.compliant`](../../Impl/JsonRpcLean/Conformance.lean) は純粋なハンドラの結果から作った契約に対して `Server.run` の適合性を示す。参照実装は `rpc.` 拡張を持たず、予約名への要求には −32601 を返す。
- [`serveIO_correct`](../../Impl/JsonRpcLean/Server/IO.lean) は一つの実行履歴で状態遷移と出力の両方を説明する。`IO.Error` は呼び出しごとに捕捉し、状態を巻き戻さず次へ進む。
- [`serveIO_conforms`](../../Impl/JsonRpcLean/Conformance.lean) はその実行から規格が許す応答を取り出し、出力文字列との対応を [`Printed`](../../Impl/JsonRpcLean/Wire/Printed.lean) で示す。拡張の差し替えに関する一般定理は許される応答を扱い、副作用の同一性までは主張しない。

`serveIO_conforms` の入力は `(Lean.Json.parse wire).toOption` で、契約はハンドラが何らかの状態で返しうる結果から作る。たとえばこの定理だけでは `put` の直後の `get` が同じ値を返すことまでは言えない。その性質には [Store](../../examples/JsonRpc/Store.lean) の状態に関する証明が要る。

規格の解釈と Lean の定義との対応は人が確認する。Lean の IO モデル、JSON パーサー、フィールド検索、文字列のエスケープ、整数の表示に依存する。[出力規則](../../Impl/JsonRpcLean/Wire/Render.lean)の証明は、再パースによる往復性を含まない。メソッドの業務仕様、外部処理の停止性、ネイティブ実行、通信と配送は保証の範囲外。

## 検証

```sh
lake build JsonRpcLean
lake env lean --stdin <<'LEAN'
import JsonRpcLean
#print axioms JsonRpc.Protocol.Batch.ids
#print axioms JsonRpc.Server.compliant
#print axioms JsonRpc.serveIO_conforms
#print axioms JsonRpc.serveIO_correct
LEAN
lake test -- JsonRpc
```

[相互運用性の検査](../../Interop/JsonRpc/store.mjs)ではネイティブ実行の出力を Node.js で読み、十進数、Unicode、制御文字などを確認する。

`lake test -- proofs` で Ping の証明とライブラリの公理依存も検査できる。生成したバッチが Node.js のモデルと異なる場合はシードと縮小した入力を表示する。`WEBLIB_SEED=42 lake test -- JsonRpc` のようにシードを指定して再現できる。

## 旧 `jsonrpc` パッケージからの移行

[Weblib の導入手順](../../README.ja.md#lean-で使う)に沿って依存先を変更する。従来の `jsonrpc` パッケージと同じ import 名を使える。

`Message.request` を `Request.withId` に、`Message.notification` を `Request.notification` に変更する。パターンマッチの `.request` も `.withId` に変わる。名前空間は `JsonRpc` のまま。
