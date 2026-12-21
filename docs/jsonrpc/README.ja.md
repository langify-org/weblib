# JSON-RPC 2.0

[English](README.md) · **日本語** · [Weblib](../../README.ja.md)

[JSON-RPC 2.0](https://www.jsonrpc.org/specification) の仕様を Lean 4 で定式化したもの。

```lean
import JsonRpc
open JsonRpc

#check Request.withId
#check Request.notification
#check Protocol.Exchange
#check Compliant
#check Compliant.notification_silent
```

`Protocol.Exchange` は入力と許される応答の関係。すべての入力でこの関係を満たすサーバーを [`Compliant`](../../JsonRpc/Server/Defs.lean) と定義する。

| 条文 | 定義と定理 |
| --- | --- |
| §4 | [要求と通知](../../JsonRpc/Request.lean) · [ID の対応と無応答](../../JsonRpc/Server/Laws.lean) |
| §5 | [応答とエラー](../../JsonRpc/Response.lean) |
| §6 | [バッチ](../../JsonRpc/Batch/Defs.lean) · [応答の順序と ID の重複](../../JsonRpc/Batch/Permutation.lean) |
| §8 | [予約メソッド](../../JsonRpc/Extensions.lean) · [拡張の差し替え](../../JsonRpc/Server/Extensions.lean) |

仕様と定理だけをビルドするには `lake build JsonRpc`。参照実装も使う場合は `import JsonRpcLean`。

## 使ってみる

Lean 4.37.1 で `bash tests/check.sh` を実行すると、証明の検査とネイティブ実行の差分テストが走る。

- [Ping](../../examples/JsonRpc/Ping.lean) で「引数を省略した ping は pong を返す」という契約を先に書き、サーバー全体の適合性を証明する。
- [Store](../../examples/JsonRpc/Store.lean) で通知による書き込みと、次の要求への応答を実行する。
- [設計判断](design.ja.md) で、なぜ規格と参照実装にそれぞれバッチの定義があるかを読む。

[導入・移行・証明の範囲](implementation.ja.md) · [適合性の証明](../../implementations/JsonRpcLean/Conformance.lean)
