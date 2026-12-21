# Weblib

**Web 標準のための Mathlib を目指す Lean 4 ライブラリ**

JSON や JSON-RPC の定義と定理を使って、自分の実装が規格の条件を満たすことを証明できます。

[English](README.md) · [ドキュメント](docs/README.ja.md) · [設計方針](docs/principles.ja.md)

## 最初の例　うるう日

どちらも書式は `YYYY-MM-DD`。2月29日があるのはうるう年だけです。

```lean
import FullDate

#eval FullDate.isValid "2024-02-29"  -- true
#eval FullDate.isValid "2025-02-29"  -- false
```

- `Shape` — 年月日の書式に合う
- `Valid` — その日が暦に存在する

[判定から証明までの解説](docs/standards/date.ja.md) · [Lean の定義](Spec/FullDate.lean)

## 形式化した規格と外部照合

表の数字は **一致した件数 / 照合した件数** を表します。

| 規格 | Lean で定義した範囲 | 差分 PBT | 公開テスト集 |
| --- | --- | ---: | ---: |
| [JSON · RFC 8259](docs/json/README.ja.md) | テキストの文法、構文木、値の解釈 | — | 283 / 283 |
| [JSON Schema · 2020-12](docs/jsonschema/README.ja.md) | 文書の評価と値の検証 | — | 文書評価 1,392 / 1,392 |
| [JSON-RPC 2.0](docs/jsonrpc/README.ja.md) | 要求、通知、バッチで許される応答 | [逐次処理 48 / 48 バッチ](Interop/JsonRpc/) | — |
| [JSON Pointer · RFC 6901](docs/standards/addresses.ja.md) | キー列への復号と値の選択 | [復号 128 / 128 件](Interop/JsonPointer/) | 34 / 34 |
| [相対 JSON Pointer · draft -01](Spec/JsonPointer/Relative.lean) | 階層数とその後に続く構文 | — | 29 / 29 |
| [URI · RFC 3986](docs/standards/addresses.ja.md) | URI と URI 参照の構文、相対参照の解決 | — | 構文 72 / 72 |
| [日付 · RFC 3339](docs/standards/date.ja.md) | 年月日の書式と暦の条件 | — | 76 / 76 |
| [UUID · RFC 4122](Spec/Uuid.lean) | ハイフンで区切った十六進表記 | — | 23 / 23 |
| [UTF-8 · RFC 3629](docs/standards/addresses.ja.md) | バイト列の文法と文字列の符号化 | — | — |
| [ABNF · RFC 5234](docs/standards/abnf.ja.md) | 文法規則、導出、型とパーサーの生成 | — | — |

### 表の読み方

- **差分 PBT** — ランダムに生成した入力を別の実装やモデルと比較した結果（既定シードで1回分）
- **公開テスト集** — 期待結果が指定された事例との比較
- **—** — その項目に専用の照合なし

<details>
<summary>JSON Schema の内訳</summary>

| 対象 | 対応範囲 |
| --- | ---: |
| 文書の評価 | 1,392 / 1,392 件 |
| 参照実装の CLI | 920 / 1,392 件 |
| `format` の種類 | 6 / 19 形式 |
| `format` の事例 | 234 / 810 件 |

`format` の件数はポインター・URI・日付・UUID の各行を合わせたものです。

</details>

[定義と証明の一覧](docs/README.ja.md) · [照合の範囲と再現方法](Interop/README.ja.md)

## 使い始める

### 1. プロジェクトに追加する

Lean 4.37.1 のプロジェクトで `lakefile.toml` に追記します。

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "2d6223ec7c2b074bba227d643db3ff4f4e435371"
```

### 2. うるう日の例を実行する

冒頭のコードを `DateExample.lean` に保存して実行します。

```sh
lake update weblib
lake lean DateExample.lean
```

- `import FullDate` — 日付の仕様だけを読み込む
- `import Weblib` — 全分野の仕様を読み込む

## 開発に参加する

- [規格を Lean に移す](docs/standards/porting.ja.md)
- [文法から型とパーサーを作る](docs/standards/abnf.ja.md)

| リポジトリでの操作 | コマンド |
| --- | --- |
| 仕様と証明を検査する | `lake test -- spec` |
| 外部照合の結果を表示する | `nix run .#coverage` |
