# jsonrpc

[English](README.md) · **日本語**

[JSON-RPC 2.0](https://www.jsonrpc.org/specification) の仕様を Lean 4 で定式化したもの。

```lean
import JsonRpc
open JsonRpc

#check Protocol.Exchange
#check Compliant
#check Compliant.notification_silent
```

`Protocol.Exchange` は入力と許される応答の関係。すべての入力でこの関係を満たすサーバーを [`Compliant`](JsonRpc/Server/Defs.lean) と定義する。

| 条文 | 定義と定理 |
| --- | --- |
| §4 | [要求と通知](JsonRpc/Request.lean) · [ID の対応と無応答](JsonRpc/Server/Laws.lean) |
| §5 | [応答とエラー](JsonRpc/Response.lean) |
| §6 | [バッチ](JsonRpc/Batch/Defs.lean) · [応答の順序と ID の重複](JsonRpc/Batch/Permutation.lean) |
| §8 | [予約メソッド](JsonRpc/Extensions.lean) · [拡張の差し替え](JsonRpc/Server/Extensions.lean) |

仕様と定理だけをビルドするには `lake build JsonRpc`。参照実装も使う場合は `import JsonRpcLean`。

[実行例](Examples.lean) · [適合性の証明](JsonRpcLean/Conformance.lean) · [使い方と証明の範囲](docs/implementation.ja.md)
