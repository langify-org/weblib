# Weblib

[English](README.md) · [ドキュメント](docs/README.ja.md)

Weblib は Web 標準の数学的な定義と定理を集めた Lean 4 ライブラリです。Web 標準のための Mathlib を目指しています。

## 設計方針

複数の規格に共通する概念は一度だけ定義し、その性質を証明して各規格で再利用します。

たとえば、文法に合う JSON テキストからは構文木が一意に決まります。JSON Schema と JSON-RPC は、この[一意性の定理](Spec/JsonText/Uniqueness.lean)を共有しています。

[定義と定理の設計](docs/principles.ja.md) · [規格間の依存関係](docs/standards/README.ja.md)

## 収録している規格

| 規格 | Lean で定義した範囲 |
| --- | --- |
| [JSON · RFC 8259](docs/json/README.ja.md) | テキストの文法、構文木、値の解釈 |
| [JSON Schema · 2020-12](docs/jsonschema/README.ja.md) | 文書の評価と値の検証 |
| [JSON-RPC 2.0](docs/jsonrpc/README.ja.md) | 要求、通知、バッチで許される応答 |
| [JSON Pointer · RFC 6901](docs/standards/addresses.ja.md) | キー列への復号と値の選択 |
| [相対 JSON Pointer · draft -01](Spec/JsonPointer/Relative.lean) | 階層数とその後に続く構文 |
| [URI · RFC 3986](docs/standards/addresses.ja.md) | URI と URI 参照の構文、相対参照の解決 |
| [日付 · RFC 3339 §§5.6–5.7](docs/standards/date.ja.md) | 年月日の書式と暦の条件 |
| [UUID · RFC 4122](Spec/Uuid.lean) | ハイフンで区切った十六進表記 |
| [UTF-8 · RFC 3629](docs/standards/addresses.ja.md) | バイト列の文法と文字列の符号化 |
| [ABNF · RFC 5234 / 7405](docs/standards/abnf.ja.md) | 文法規則と導出、型付きパーサーの構成 |

<details>
<summary>外部照合の結果（差分 PBT・公開テスト集）</summary>

表の数字は「一致した件数 / 比較した件数」です。差分 PBT ではランダムに生成した入力を別の実装やモデルと照合します。

| 規格 | 差分 PBT | 公開テスト集 |
| --- | ---: | ---: |
| [JSON · RFC 8259](docs/json/README.ja.md) | — | 283 / 283 |
| [JSON Schema · 2020-12](docs/jsonschema/README.ja.md) | — | 文書評価 1,392 / 1,392 |
| [JSON-RPC 2.0](docs/jsonrpc/README.ja.md) | [逐次処理 48 / 48 バッチ](Interop/JsonRpc/) | — |
| [JSON Pointer · RFC 6901](docs/standards/addresses.ja.md) | [復号 128 / 128 件](Interop/JsonPointer/) | 構文 34 / 34 |
| [相対 JSON Pointer · draft -01](Spec/JsonPointer/Relative.lean) | — | 29 / 29 |
| [URI · RFC 3986](docs/standards/addresses.ja.md) | — | 構文 72 / 72 |
| [日付 · RFC 3339 §§5.6–5.7](docs/standards/date.ja.md) | — | 76 / 76 |
| [UUID · RFC 4122](Spec/Uuid.lean) | — | 23 / 23 |

[集計範囲と再現方法](Interop/README.ja.md)

</details>

## Lean で使う

Lean 4.37.1 のプロジェクトで `lakefile.toml` に次の依存関係を追加し、`lake update weblib` を実行します。

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "2d6223ec7c2b074bba227d643db3ff4f4e435371"
```

`import Weblib` で全分野の仕様と定理を読み込めます。必要な規格だけを読み込むこともできます。

```lean
import JsonText

#check JsonText.Text.unique
```

## ドキュメント

- [モジュールと定理の索引](docs/README.ja.md)
- [JSON Schema と JSON-RPC を組み合わせた実例](examples/README.ja.md)
- [規格の形式化に参加する](CONTRIBUTING.ja.md)
