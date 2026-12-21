# Weblib

[English](README.md) · **日本語** · [ドキュメント](docs/README.ja.md) · [設計方針](docs/principles.ja.md)

**Weblib は、JSON や JSON-RPC などの Web 標準が定めるルールを Lean 4 で書いたライブラリです。** 規格の条文を読みながら具体例を試したり、自分の実装がルールを満たすことを証明したりできます。

## 例　日付の書式と、実在する日付

`2024-02-29` と `2025-02-29` はどちらも年・月・日の桁数が合っています。実際に2月29日があるのは、うるう年の2024年だけです。

```lean
import FullDate

#eval FullDate.isValid "2024-02-29"  -- true
#eval FullDate.isValid "2025-02-29"  -- false
```

Weblib では「書式に合う」を `Shape`、「暦に存在する」を `Valid` と書き分けます。[うるう日の解説](docs/standards/date.ja.md)では、判定結果の読み方から、実在する日付は必ず書式にも合うという証明までを追えます。

## 何が読めるか

- **[JSON](docs/json/README.ja.md)**　同じ名前のキーが二つあるとき、パーサーは何を残すか。
- **[JSON Schema](docs/jsonschema/README.ja.md)**　`properties` に書いた項目がなくても、なぜ検査を通るのか。
- **[JSON-RPC](docs/jsonrpc/README.ja.md)**　通知を含むバッチに、サーバーは何件応答するか。

[全分野の一覧](docs/README.ja.md)から、扱っている条文、Lean の定義と証明、利用できる参照実装をたどれます。各章に証明の前提と対象外の範囲を記しています。

## 使い始める

Lean 4.37.1 のプロジェクトで `lakefile.toml` に次を追加し、`lake update weblib` を実行します。

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "2d6223ec7c2b074bba227d643db3ff4f4e435371"
```

上の例を `DateExample.lean` に保存し、`lake lean DateExample.lean` で実行できます。`import Weblib` で全分野の仕様を、`import FullDate` のように書くと必要な分野だけを読み込めます。外部の Lean パッケージは不要です。

このリポジトリを取得した場合は、ルートで `lake test -- spec` を実行すると仕様と証明をまとめて検査できます。[規格を Lean に移す手順](docs/standards/porting.ja.md)と[外部照合の実行方法](Interop/README.ja.md)も用意しています。
