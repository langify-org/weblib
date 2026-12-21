# JSON-RPC の型とメソッドの契約

[ドキュメント](../README.ja.md) · [English](design.md) · [仕様の目次](README.ja.md)

`ping` が `pong` を返すと決めるのはアプリケーションだ。JSON-RPC は要求のどの情報を応答に残すか、どの要求に応答してよいかを決める。

## 通知も要求の一種

[§4.1](https://www.jsonrpc.org/specification#notification) は ID を省略した要求を通知と呼ぶ。[Request](../../Spec/JsonRpc/Request.lean) の二つのコンストラクタがこの区別に対応する。

| JSON の id | Lean | ハンドラの結果をどう扱うか |
| --- | --- | --- |
| 省略 | `Request.notification c` | 処理の結果を応答に含めない |
| `null` | `Request.withId .null c` | 同じ `null` を付けて返す |
| 文字列または数値 | `Request.withId id c` | 同じ ID を付けて返す |

`Option RequestId` を持つ構造体でも同じ情報を表せる。ここでは [Reply](../../Impl/JsonRpcLean/Server/Reply.lean) の型が変わる境界をパターンマッチで直接読める帰納型を選んだ。ハンドラに渡す `Call` には method と params だけが入る。ID はサーバーが管理する。

[Response](../../Spec/JsonRpc/Response.lean) の `Outcome` は result と error のどちらか一方を持つ。二つの省略可能なフィールドを設けると、片方だけがあることを別途証明する必要がある。

## なぜバッチの定義が二つあるのか

[§6](https://www.jsonrpc.org/specification#batch) の例として、同じ ID を持つ二つの要求と一つの通知を考える。応答の ID を集合にすると、応答が一つ欠けても気付けない。

たとえば ID が順に `[7, 9, 7]` なら応答順 `[7, 7, 9]` は許される。`[7, 9]` では 1 件足りない。

- [Protocol.Batch](../../Spec/JsonRpc/Batch/Defs.lean) は各要素と応答の対応を作り、最後に並べ替えを許す。`Batch.ids` は重複を保つ順列を証明する。
- [Semantics.Batch](../../Impl/JsonRpcLean/Semantics/Trace.lean) は入力順に実行した呼び出し履歴も記録する。通常の通知も履歴に入る。`Batch.ids` はリストの等式を証明する。
- [Semantics.Batch.refines](../../Impl/JsonRpcLean/Conformance.lean) は履歴中の各結果が契約を満たすとき、実行から規格に必要な対応を取り出す。

規格側を実行履歴でパラメータ化すると、規格を読む段階でハンドラのモデルまで理解する必要が生じる。二つの関係の違いを定理で明示した。並列サーバーにも同じ `Protocol.Exchange` を使える。

## 適合性はどの契約に対するものか

[Server.compliant](../../Impl/JsonRpcLean/Conformance.lean) の通常メソッドの契約は、純粋なハンドラから決まる。例えば常にエラーを返すハンドラでも、自分の結果と整合する契約には適合しうる。

[Ping](../../examples/JsonRpc/Ping.lean) は先に「引数を省略した ping は pong を返す」と定める。各メソッドで許される結果がこの契約に含まれることを示すと、[Compliant.weaken](../../Spec/JsonRpc/Server/Extensions.lean) がすべての入力に証明を広げる。

`serveIO_correct` は実行履歴と状態遷移を結ぶ。`serveIO_conforms` では各呼び出しが取り得る結果だけに注目する。任意のストアで書き込み後の読み取りが同じ値を返すことは、個別のストアに対する証明が必要になる。

[`Ping.compliant`](../../examples/JsonRpc/Ping.lean) を読むときは `api` と `handle` を並べて見る。たとえば `ping` に引数があれば `api` が要求するのはエラーコード `-32602` だ。`handle` は `invalidParams` を返し、証明ではその結果がコードの条件を満たすことを確かめる。
