# Weblib

**Web 標準のための Mathlib を目指す Lean 4 ライブラリ**

Weblib は RFC をはじめとする Web 標準の定義と定理を集めています。

[English](README.md) · [ドキュメント](docs/README.ja.md) · [設計方針](docs/principles.ja.md)

## JSON-RPC の通知と応答

JSON-RPC で同じ `ping` を 2 件まとめて送ります。

```json
[
  {"jsonrpc":"2.0","method":"ping"},
  {"jsonrpc":"2.0","method":"ping","id":null}
]
```

応答が返るのは **2 件目だけ** です。1 件目は `id` を省略した通知です。2 件目には `null` という ID があります。

[通知の規則 (§4.1)](https://www.jsonrpc.org/specification#notification) と [バッチの規則 (§6)](https://www.jsonrpc.org/specification#batch) を合わせると、サーバーが何も返さないのは次の 2 通りに限られます。

- 通知を単独で受け取ったとき
- 空でないバッチの全件が通知だったとき

空のバッチ `[]` にはエラー応答が必要です。

```lean
import JsonRpc
open JsonRpc

example (h : Protocol.Exchange api input reply) :
    reply = none ↔ Protocol.notificationsOnly input :=
  h.silent
```

[`Exchange`](Spec/JsonRpc/Server/Defs.lean) はメソッドの契約 `api` のもとで許される入力と応答の組を表します。[定理 `silent`](Spec/JsonRpc/Server/Laws.lean) によれば、この規則に従う限り、無応答（`reply = none`）と通知だけの入力（`notificationsOnly`）は同値（`↔`）です。

[JSON-RPC の定義を読む](docs/jsonrpc/README.ja.md) · [Lean 入門編](docs/standards/date.ja.md)

## 規格ごとの形式化と外部照合

**差分 PBT** では入力をランダムに生成し、別の実装やモデルと結果を比べます。**公開テスト集**の列は期待値が指定された事例との比較です。数字は「一致した件数 / 比べた件数」を表します。

| 規格 | Lean で定義した範囲 | 差分 PBT | 公開テスト集 |
| --- | --- | ---: | ---: |
| [JSON · RFC 8259](docs/json/README.ja.md) | テキストの文法、構文木、値の解釈 | — | 283 / 283 |
| [JSON Schema · 2020-12](docs/jsonschema/README.ja.md) | 文書の評価と値の検証 | — | 文書評価 1,392 / 1,392 |
| [JSON-RPC 2.0](docs/jsonrpc/README.ja.md) | 要求、通知、バッチで許される応答 | [逐次処理 48 / 48 バッチ](Interop/JsonRpc/) | — |
| [JSON Pointer · RFC 6901](docs/standards/addresses.ja.md) | キー列への復号と値の選択 | [復号 128 / 128 件](Interop/JsonPointer/) | 構文 34 / 34 |
| [相対 JSON Pointer · draft -01](Spec/JsonPointer/Relative.lean) | 階層数とその後に続く構文 | — | 29 / 29 |
| [URI · RFC 3986](docs/standards/addresses.ja.md) | URI と URI 参照の構文、相対参照の解決 | — | 構文 72 / 72 |
| [日付 · RFC 3339 §§5.6–5.7](docs/standards/date.ja.md) | 年月日の書式と暦の条件 | — | 76 / 76 |
| [UUID · RFC 4122](Spec/Uuid.lean) | ハイフンで区切った十六進表記 | — | 23 / 23 |
| [UTF-8 · RFC 3629](docs/standards/addresses.ja.md) | バイト列の文法と文字列の符号化 | — | — |
| [ABNF · RFC 5234 / 7405](docs/standards/abnf.ja.md) | 文法と導出、有限展開できる規則からの型とパーサーの生成 | — | — |

差分 PBT は既定シードでの 1 回分です。— は専用の照合がない項目を示します。件数から規格全体の形式化率は求められません。

<details>
<summary>JSON Schema の文書評価と CLI で件数が違う理由</summary>

[`$ref` などを扱う文書評価](docs/jsonschema/document.ja.md)は選んだ 1,392 件すべてで期待値と一致しました。[参照 CLI](docs/jsonschema/implementation.ja.md) は参照を含まない条件に変換できる範囲を扱い、920 件で一致し 472 件を未対応と報告しました。

別集計の [`format`](docs/standards/formats.ja.md) は 19 形式のうち 6 形式に対応しています。表のポインター 2 種・URI 2 種・日付・UUID の合計が 234 件で、残る 576 件は未対応です。

</details>

[照合の条件と再現方法](Interop/README.ja.md)

## Lean で使う

Lean 4.37.1 のプロジェクトで `lakefile.toml` に次の依存関係を追加します。

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "2d6223ec7c2b074bba227d643db3ff4f4e435371"
```

上の Lean コードを `RpcExample.lean` に保存して実行します。証明が通ると `example` は何も出力しません。

```sh
lake update weblib
lake lean RpcExample.lean
```

規格ごとに `import FullDate` や `import JsonRpc` を選べます。すべての仕様と定理を読み込むには `import Weblib` を使います。参照実装は別モジュールです。

## 目的別に読む

- [規格の条文から Lean の定義と定理を探す](docs/README.ja.md)
- [JSON Schema と JSON-RPC を組み合わせる](examples/README.ja.md)
- [新しい条文を Lean に移す](docs/standards/porting.ja.md)
