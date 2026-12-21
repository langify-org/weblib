# jsonrpc

Lean 4 で [JSON-RPC 2.0 の単一メッセージ (§§4–5)](https://www.jsonrpc.org/specification) を読み書きする小さなライブラリです。Lean 標準の JSON を使い、外部パッケージには依存しません。

同じ `ping` でも、`id` を省くと通知になり、`null` を指定すると応答が必要になります。

| 受信 | 送信 |
| --- | --- |
| `{"jsonrpc":"2.0","method":"ping"}` | 何も送らない |
| `{"jsonrpc":"2.0","method":"ping","id":null}` | `{"id":null,"jsonrpc":"2.0","result":"ping"}` |

## 試す

```sh
lake build
lake env lean --run Examples.lean
```

[Examples.lean](Examples.lean) のハンドラはメソッド名をそのまま返します。

```lean
import JsonRpc

open JsonRpc

def handle : (m : Message) → Reply m
  | .request _ call => .success (.str call.method)
  | .notification _ => ()
```

入力によってハンドラの返せる型が決まります。要求なら成功か失敗を選び、通知なら `Unit` を返します。`respond m (handle m)` が元の ID を付けるか、送信を省くかを決めます。

## 何を信頼するか

1. [Basic](JsonRpc/Basic.lean) で型と応答規則を読む。`params` は省略、配列、オブジェクトのいずれかです。`Outcome` は成功と失敗の両方を同時に持てません。
2. [Codec](JsonRpc/Codec.lean) で `Lean.Json` との変換を読む。形式が合わなければ `decode` は `none` を返します。
3. [Laws](JsonRpc/Laws.lean) で実装に対する定理を読む。

| 定理 | 保証 |
| --- | --- |
| `Message.roundtrip` | 任意の要求・通知について `decode (encode m) = some m` |
| `Response.roundtrip` | 任意の応答について `decode (encode r) = some r` |
| `notification_silent` | 通知に対する `respond` は常に `none` |
| `request_correlated` | 要求に対する `respond` は元の ID と指定した結果を返す |

証明の両端は型付きの値で、中間は `Lean.Json` です。未知のフィールドは読み飛ばすので、受信した JSON の完全な復元は保証しません。文字列のパースと出力は実行例で確認しています。4 定理の公理依存は Lean 標準の `propext`、`Classical.choice`、`Quot.sound` です。

## この版の範囲

- 数値 ID は `JsonNumber` で保持します。仕様は小数部のある ID と `null` の利用を推奨していません。
- `error.code` は Lean の `JsonNumber` で小数桁数が 0 の整数だけを受け付けます。`1.0` は拒否します。
- バッチ、パース失敗や不正な要求に対するエラーの生成、予約された `rpc.` メソッドの管理、通信は扱いません。応答の ID に関する保証は `respond` を通る場合に適用されます。
