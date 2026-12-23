# Weblib ドキュメント

[Weblib](../README.ja.md) · [English](README.md) · [設計方針](principles.ja.md) · [開発に参加する](../CONTRIBUTING.ja.md)

[規格の選定基準](../policy/scope.ja.md) · [マイルストーンの対象](progress/targets.md) · [カバレッジの読み方](../policy/coverage.ja.md) · [比較結果](progress/comparisons.md)

[規範ポリシー体系](../policy/README.ja.md) · [Lean 4 規約](../policy/lean-style.ja.md) · [依存・還元・信頼境界](../policy/trust.ja.md) · [再利用の棚卸し](records/reuse.ja.md) · [還元候補](records/upstream.ja.md)

## 規格別ガイド

- [ABNF](standards/abnf.ja.md) — 規則列の読み取り、語の導出、型付きパーサー
- [URI](standards/addresses.ja.md) — 参照解決、比較、利用側の方針
- [HTTP](standards/http.ja.md) — 行を結合できる条件と Content-Type による処理の選択
- [Server-Sent Events](standards/sse.ja.md) — 送信側の文法、バイト列の分割受信、イベントの配信
- [JSON](json/README.ja.md) — テキストの文法、構文木、値への変換
- [JSON Schema](jsonschema/README.ja.md) — 値の制約、[参照を含む文書の評価](jsonschema/document.ja.md)、[文字列の形式](standards/formats.ja.md)
- [JSON-RPC](jsonrpc/README.ja.md) — 要求と応答、通知、バッチ、[メソッドの契約](jsonrpc/design.ja.md)

複数の規格にまたがる定義は[規格の依存関係](standards/README.ja.md)にまとめています。

## モジュールと定理の索引

表の名前は一部の名前空間を省略しています。定理の型は Lean の `#check` で確認できます。

```lean
import JsonRpc

#check JsonRpc.Compliant.silent
```

| モジュール | 解説 | 定義 | 定理 |
| --- | --- | --- | --- |
| `FullDate` | [日付](standards/date.ja.md) | [`Represents`](../Spec/FullDate.lean) | [`Valid.shape`](../Spec/FullDate.lean) |
| `JsonText` | [JSON](json/README.ja.md) | [`Text`](../Spec/JsonText/Grammar.lean) | [`Text.unique`](../Spec/JsonText/Uniqueness.lean) |
| `JsonSchema` | [値の制約](jsonschema/README.ja.md) | [`Schema.Satisfies`](../Spec/JsonSchema/Schema.lean) | [`Value.equivalent_iff`](../Spec/JsonSchema/Invariance.lean) |
| `JsonSchema` | [文書の評価](jsonschema/document.ja.md) | [`Draft202012.Judgment`](../Spec/JsonSchema/Document.lean) | [`Judgment.unique`](../Spec/JsonSchema/Document.lean) |
| `JsonRpc` | [要求と応答](jsonrpc/README.ja.md) | [`Protocol.Exchange`](../Spec/JsonRpc/Server/Defs.lean) | [`Compliant.silent`](../Spec/JsonRpc/Server/Laws.lean) |
| `JsonPointer` | [値の選択](standards/porting.ja.md) | [`Selects`](../Spec/JsonPointer.lean) | [`Selects.unique`](../Spec/JsonPointer.lean) |
| `JsonPointer.Relative` | [相対ポインター](standards/formats.ja.md) | [`Syntax`](../Spec/JsonPointer/Relative.lean) | [`isPointer_iff`](../Spec/JsonPointer/Relative.lean) |
| `Uri` | [参照解決](standards/addresses.ja.md) | [`Resolves`](../Spec/Uri/Resolution.lean) | [`resolve_iff`](../Spec/Uri/Resolution.lean) |
| `UriDecide` | [スキーム別の正規化](standards/addresses.ja.md) | [`Uri.Normalizes`](../Spec/Uri/Normalization.lean) | [`Uri.normalize_iff`](../Decide/UriDecide/Normalization.lean) |
| `Http` | [行の順序と抽出](standards/http.ja.md) | [`SameFields`](../Spec/Http/Fields.lean) | [`sameFields_iff`](../Spec/Http/Order.lean) |
| `Sse` | [イベントストリームの解釈](standards/sse.ja.md) | [`Interprets`](../Spec/Sse.lean) | [`read_iff`](../Decide/SseDecide.lean) |
| `Utf8` | [バイト列](standards/addresses.ja.md) | [`Valid`](../Spec/Utf8.lean) | [`validate_iff`](../Spec/Utf8.lean) |
| `Uuid` | [UUID の表記](standards/formats.ja.md) | [`Syntax`](../Spec/Uuid.lean) | [`isUuid_iff`](../Spec/Uuid.lean) |
| `Abnf.Source` | [原文の読み取り](standards/abnf.ja.md) | [`Reads`](../Spec/Abnf/Source/Syntax.lean) | [`read_iff`](../Spec/Abnf/Source.lean) |
| `Abnf.Codec` | [文法と構文解析](standards/abnf.ja.md) | [`Abnf.Derives`](../Spec/Abnf.lean) | [`Codec.parse_iff`](../Spec/Abnf/Codec/Basic.lean) |

## 利用例

- HTTP の仕様だけで示す[プロキシの透過性](../examples/Http/Proxy.lean)と [SSE への受け渡し](../examples/Http/Events.lean)
- [Lean 入門　日付の書式と暦](standards/date.ja.md)
- [JSON-RPC の引数を JSON Schema で検査する](../examples/README.ja.md)

## 決定手続きと応用サンプルを試す

| 解説 | import | 同値定理・適合性定理 |
| --- | --- | --- |
| [ABNF 規則の合成](standards/abnf.ja.md) | `AbnfDecide` | [`compile_iff`](../Decide/AbnfDecide.lean) |
| [HTTP Content-Type](standards/http.ja.md) | `HttpDecide` | [`ContentType.present_possible`](../Decide/HttpDecide/ContentType.lean) |
| [JSON のパーサー](json/implementation.ja.md) | `JsonTextDecide` | [`parse_iff`](../Decide/JsonTextDecide.lean) |
| [JSON Schema の判定器](jsonschema/implementation.ja.md) | `JsonSchemaDecide` | [`validate_iff`](../Decide/JsonSchemaDecide/Correctness.lean) |
| [JSON-RPC コーデックと逐次サーバー例](jsonrpc/implementation.ja.md) | `JsonRpcDecide` / `JsonRpcServer` | [`Request.decode_correct`](../Decide/JsonRpcDecide/Codec/Correctness.lean) · [`Server.compliant`](../examples/JsonRpcServer/Conformance.lean) |

[外部照合の結果と実行方法](../Interop/README.ja.md) · [旧 jsonrpc パッケージからの移行](jsonrpc/migration.ja.md)
