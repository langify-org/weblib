# jsonrpc

[English](README.md) · **日本語**

Lean 4 で書いた [JSON-RPC 2.0](https://www.jsonrpc.org/specification) のコーデックとサーバーです。メソッドの中身と通信方法は利用側で決めます。ライブラリは JSON 文書を一つ受け取り、応答の有無と内容を決めます。外部の Lean パッケージには依存しません。

## 呼び出しは二つ、応答は一つ

Lean 4.35.0（[lean-toolchain](lean-toolchain)）で、このリポジトリの[実行例](Examples.lean)を試せます。

```sh
lake build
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

最初の `put` は ID を省略した通知です。値を書き込み、応答は返しません。次の `get` は書き込まれた値を読み出します。この例では一つの文書を処理する間だけ値を保持します。

[`Batch.calls` と `Batch.ids`](JsonRpc/Server/Laws.lean) は、この違いを二つのリストで表します。例の呼び出し順は `[put, get]`、応答 ID の列は `[7]` です。同じ ID が何度現れても、順序と出現回数を保つことを証明しています。

## 自分のプロジェクトで使う

`lakefile.toml` に依存を追加し、`lake update jsonrpc` と `lake build` を実行します。

```toml
[[require]]
name = "jsonrpc"
git = "https://github.com/langify-org/jsonrpc.git"
rev = "fa4dbc0bb30417d9536f81bdf80910f7dbd350fe"
```

```lean
import JsonRpc
open JsonRpc

def ping : Handler Id := fun call =>
  match call.method, call.params with
  | "ping", none => .ok (.str "pong")
  | "ping", _ => .error .invalidParams
  | _, _ => .error .methodNotFound

#eval serve ping r#"{"jsonrpc":"2.0","id":null,"method":"ping"}"#
#eval serve ping r#"{"jsonrpc":"2.0","method":"ping"}"#
```

一つ目は ID が `null` の応答を返します。二つ目は `none` を返します。**`none` のときは何も送信しません。** メソッドの結果が JSON の `null` であれば、その値を含む応答を送ります。

| 入口 | 入力と出力 |
| --- | --- |
| [`Message.decode`、`Response.decode`](JsonRpc/Codec.lean) | 一つの `Lean.Json` から型付きのメッセージや応答を取り出します。逆方向の変換は `encode` です。 |
| [`dispatch`](JsonRpc/Server/Protocol.lean) | パース済みの JSON を受け取り、ハンドラのモナドで応答の有無と JSON を返します。 |
| [`serve`](JsonRpc/Server/Protocol.lean) | 文書全体を文字列で受け取り、同じモナドで応答の有無と文字列を返します。 |
| [`serveIO`](JsonRpc/Server/IO.lean) | `IO` ハンドラと文書を受け取り、`BaseIO (Option String)` を返します。呼び出しごとに `IO.Error` を捕捉してバッチを続けます。 |

## Lean で何を証明したか

最上位の定理 [`serveIO_correct`](JsonRpc/Server/IO.lean) から読めます。

```lean
theorem serveIO_correct (invoke : Handler IO) (wire : String) (s : Void IO.RealWorld) :
    let out := serveIO invoke wire s
    ∃ t, Spec.IOTrace invoke s t out.state ∧ Spec.exchange wire t out.val
```

ここで重要なのは、**ハンドラによる状態の変化とサーバーの出力を、同じ履歴 `t` で説明できる**ことです。履歴は呼び出しと結果の組を順に並べたもので、証明にだけ使います。実行時にログは取りません。メソッドが `IO.Error` を投げた場合も、それまでの変更は巻き戻さず、その時点の状態から次の呼び出しを始めます。

[サーバーの仕様](JsonRpc/Server/Specification.lean)は、小さい単位から次の順に読めます。

1. `Evaluation` が、どの呼び出しをハンドラに渡し、その結果をどう扱うかを定めます。
2. `Item` が、一つの入力に対して起きる呼び出しと、ID を含む応答の有無を結びます。
3. `Batch` が、各要素の履歴と応答を入力順に連結します。
4. `document` が単一入力・空配列・空でないバッチを区別し、`exchange` がパース結果と送信する文字列まで結びます。

| 確認したいこと | 仕様 | 実装と証明 |
| --- | --- | --- |
| どんな JSON を受け付けるか | [型](JsonRpc/Basic.lean)・[フィールドの条件](JsonRpc/Specification.lean) | [変換](JsonRpc/Codec.lean)・[デコードと仕様の同値性](JsonRpc/Correctness.lean)・[往復性](JsonRpc/Laws.lean) |
| どのメソッドを実行するか | [メソッドのエラー](JsonRpc/Server/Method.lean)・[実行規則](JsonRpc/Server/Runs.lean) | [サーバー](JsonRpc/Server/Protocol.lean)・[`dispatch_correct` と `serve_correct`](JsonRpc/Server/Correctness.lean) |
| 何を送信するか | [`Printed`](JsonRpc/Specification.lean)・[`exchange`](JsonRpc/Server/Specification.lean) | [文字列化](JsonRpc/Wire.lean)・[IO の定理](JsonRpc/Server/IO.lean)・[純粋なサーバー、ID、無応答の定理](JsonRpc/Server/Laws.lean) |

## 規格とこの実装の選択

対応する原文は [JSON-RPC 2.0 の第4〜6章と第8章](https://www.jsonrpc.org/specification)です。

- 名前の大文字と小文字を区別し、未知のフィールドは読み飛ばします。`params` は省略・配列・オブジェクトのいずれかです。数値や明示的な `null` などは不正な要求になります。
- 文字列・数値・`null` の ID を JSON の値として保ちます。規格は `null` や小数部のある ID を推奨していません。数値の表記は変わることがあります。エラーコードは値が整数なら有効なので、`1.0` は受け付け、`1.5` は拒否します。
- 応答は `result` と `error` の片方だけを持ちます。`error.data` の省略と明示的な `null` も区別します。
- 空配列にはエラーオブジェクトを一つ返します。空でないバッチでは、入れ子の配列を含め、不正な要素ごとに一つエラーを返します。応答がないのは、有効な通知一つか、有効な通知だけの空でないバッチに限られます。

| コード | 誰がどの条件で選ぶか |
| --- | --- |
| `-32700` | Lean のパーサーが文書を拒否したとき、サーバーが ID を `null` にして返します。 |
| `-32600` | 要求の形が不正なときや空配列のとき、サーバーが ID を `null` にして返します。 |
| `-32601` | メソッドを利用できないときに返します。サーバーは `rpc.*` を予約し、拡張メソッドは実装していません。それ以外の名前はハンドラに渡します。 |
| `-32602` | ハンドラが既知のメソッドの引数を検査し、不正と判断したときに返します。 |
| `-32603` | ハンドラが内部エラーを報告したとき、または `serveIO` がメソッドの例外を捕捉したときに返します。 |
| 独自コード | `Fault.server` は −32099 以上 −32000 以下、`Fault.application` は −32768 から −32000 までの範囲外である証明を要求します。 |

## 信頼の前提と検証方法

原文の意図が Lean の述語に反映されているかは人間が確認します。証明は Lean の IO モデル、`Json.parse`、オブジェクトの検索、文字列のエスケープ、整数の文字列化を前提にしています。[`Wire.render_correct`](JsonRpc/Wire.lean) は出力が再帰的な印字規則に従うことを示します。パーサーの規格適合性や、印字した文字列を再パースしたときの往復性は未証明です。

メソッドの意味と引数検査はアプリケーションが定めます。汎用の `serve` はハンドラのモナドに従い、IO 版の定理は Lean のモデル上での正常な戻り値と `IO.Error` を扱います。ネイティブ実行、外部処理の停止性、資源制限、通信上の文書の区切りや配送は保証の範囲外です。

```sh
lake build
lake env lean --stdin <<'LEAN'
import JsonRpc
#print axioms JsonRpc.serveIO_correct
#print axioms JsonRpc.serveIO_silent
#print axioms JsonRpc.Spec.Batch.calls
#print axioms JsonRpc.Spec.Batch.ids
LEAN
```

上の定理が使う公理は `propext`、`Classical.choice`、`Quot.sound` のみです。[相互運用の確認](tests/interop.py)には `lake build store` と `python3 tests/interop.py` を実行します。ネイティブ版の出力を Python で読み、小数、Unicode、制御文字を確認します。Lean 4.35 の標準出力関数で不正な JSON になる `0e-100` も含めています。
