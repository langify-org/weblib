# Weblib

[English](README.md) · [ドキュメント](docs/README.ja.md) · [Apache-2.0](LICENSE)

**Web 標準のための Mathlib**　*バイトからブラウザまで。*

Weblib は Web 標準の定義と定理を集めた Lean 4 ライブラリです。長期的には、Web を支えるすべての標準仕様を形式化することを目指しています。

<!-- progress:start -->
## マイルストーン

**全 269 文書のうち 13 文書に棚卸し記録あり** · 431 要件 · 134 操作

<picture>
  <source media="(max-width: 540px)" srcset="docs/progress/dashboard.ja.compact.svg">
  <img src="docs/progress/dashboard.ja.svg" width="800" alt="規格群の着手数と文書別カバレッジ。数値とリンクは下の表にあります。">
</picture>

Spec カバレッジ上位 12 文書を表示しています。

<details>
<summary>文書別の件数と詳細レポート</summary>

| 文書 | Spec | Impl | Interop |
| --- | ---: | ---: | ---: |
| [ABNF · RFC 5234](docs/progress/rfc5234.md) | 18/18 (100.0%) | 6/6 (100.0%) | 17/17 (100.0%) |
| [ABNF string literals · RFC 7405](docs/progress/rfc7405.md) | 3/3 (100.0%) | 1/1 (100.0%) | 3/3 (100.0%) |
| [HTML](docs/progress/whatwg-html.md) | ? | ? | ? |
| ↳ [SSE · HTML §§9.2.5–9.2.6](docs/progress/whatwg-html.md#scopes) | 25/25 (100.0%) | 16/16 (100.0%) | 25/25 (100.0%) |
| [JSON · RFC 8259](docs/progress/rfc8259.md) | 16/19 (84.2%) | 2/3 (66.7%) | 0/18 (0.0%) |
| [JSON Pointer · RFC 6901](docs/progress/rfc6901.md) | 9/12 (75.0%) | 5/7 (71.4%) | 3/12 (25.0%) |
| [JSON Schema Core](docs/progress/core.md) | 57/131 (43.5%) | 4/12 (33.3%) | 0/123 (0.0%) |
| [JSON Schema Validation](docs/progress/validation.md) | 45/88 (51.1%) | 8/24 (33.3%) | 0/87 (0.0%) |
| [JSON-RPC](docs/progress/rpc.md) | 18/25 (72.0%) | 9/10 (90.0%) | 9/24 (37.5%) |
| [Relative JSON Pointer](docs/progress/relative.md) | 2/11 (18.2%) | 1/3 (33.3%) | 0/11 (0.0%) |
| [Timestamps · FullDate · RFC 3339](docs/progress/rfc3339.md) | 3/15 (20.0%) | 2/6 (33.3%) | 0/15 (0.0%) |
| [URI · RFC 3986](docs/progress/rfc3986.md) | 53/53 (100.0%) | 34/34 (100.0%) | 53/53 (100.0%) |
| [UTF-8 · RFC 3629](docs/progress/rfc3629.md) | 4/10 (40.0%) | 3/5 (60.0%) | 0/10 (0.0%) |
| [UUID · RFC 4122](docs/progress/rfc4122.md) | 1/21 (4.8%) | 1/7 (14.3%) | 0/21 (0.0%) |

↳ は文書内の特定の節の集計です。未分類の節がある範囲の割合は ? で示します。

</details>

<details>
<summary>全 18 規格群の進捗</summary>

文書ごとに現在の段階を一つ数えます。同じ文書が複数の規格群に入ることがあります。

| 規格群 | 未着手 | 着手 | 形式化済み | 相互運用テスト済み | 計 |
| --- | ---: | ---: | ---: | ---: | ---: |
| [IETF · Internet Standards (STD)](docs/progress/targets.md#std) | 121 | 2 | 0 | 3 | 126 |
| [IETF · HTTP · httpbis](docs/progress/targets.md#httpbis) | 34 | 0 | 0 | 0 | 34 |
| [IETF · HTTP APIs · httpapi](docs/progress/targets.md#httpapi) | 5 | 0 | 0 | 0 | 5 |
| [IETF · QUIC](docs/progress/targets.md#quic) | 11 | 0 | 0 | 0 | 11 |
| [IETF · CBOR](docs/progress/targets.md#cbor) | 12 | 0 | 0 | 0 | 12 |
| [IETF · JSON · json](docs/progress/targets.md#json) | 2 | 0 | 0 | 0 | 2 |
| [IETF · JSON · jsonbis](docs/progress/targets.md#jsonbis) | 0 | 1 | 0 | 0 | 1 |
| [IETF · JSONPath](docs/progress/targets.md#jsonpath) | 2 | 0 | 0 | 0 | 2 |
| [WHATWG · Living Standards](docs/progress/targets.md#whatwg) | 26 | 1 | 0 | 0 | 27 |
| [W3C · CSS Snapshot 2024 §2.1](docs/progress/targets.md#css) | 24 | 0 | 0 | 0 | 24 |
| [W3C · SVG, WebAssembly, WCAG](docs/progress/targets.md#w3c) | 3 | 0 | 0 | 0 | 3 |
| [Ecma · ECMA-262 & ECMA-402](docs/progress/targets.md#ecma) | 2 | 0 | 0 | 0 | 2 |
| [Unicode 17 · Core](docs/progress/targets.md#unicode) | 1 | 0 | 0 | 0 | 1 |
| [Unicode 17 · Standard Annexes](docs/progress/targets.md#uax) | 15 | 0 | 0 | 0 | 15 |
| [Dates, UUID & pointers](docs/progress/targets.md#formats) | 0 | 4 | 0 | 0 | 4 |
| [JSON Schema 2020-12](docs/progress/targets.md#schema) | 0 | 2 | 0 | 0 | 2 |
| [JSON-RPC 2.0](docs/progress/targets.md#rpc) | 0 | 1 | 0 | 0 | 1 |
| [OpenAPI & GraphQL](docs/progress/targets.md#apis) | 2 | 0 | 0 | 0 | 2 |

</details>

Spec は形式化した要件、Impl は証明付きの操作、Interop は差分 PBT で比較した要件の割合です。分母は各文書の棚卸しに基づきます。部分対応は Spec の分子に含めません。

[集計方法](standards/README.ja.md) · [比較結果・公開テスト集](docs/progress/comparisons.md) · [全対象](docs/progress/targets.md)
<!-- progress:end -->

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
| [URI · RFC 3986](docs/standards/addresses.ja.md) | URI と参照の構文、解決、正規化、比較 |
| [SSE · HTML §§9.2.5–9.2.6](docs/standards/sse.ja.md) | バイト列の分割受信、イベントの解釈、分割方法によらないことの証明 |
| [日付 · RFC 3339 §§5.6–5.7](docs/standards/date.ja.md) | 年月日の書式と暦の条件 |
| [UUID · RFC 4122](Spec/Uuid.lean) | ハイフンで区切った十六進表記 |
| [UTF-8 · RFC 3629](docs/standards/addresses.ja.md) | バイト列の文法と文字列の符号化 |
| [ABNF · RFC 5234 / 7405](docs/standards/abnf.ja.md) | 厳密な構文と導出、有限展開できる文法の型付きパーサー |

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
- [依存・還元・信頼性の方針](policy/README.ja.md)

## ライセンス

Weblib 独自の形式仕様・証明・実装・ツール・文書には [Apache License 2.0](LICENSE) を適用します。規格から取り込んだ文法や外部テストデータには、それぞれの条件が適用されます。[第三者の権利表示](THIRD_PARTY_NOTICES.md)と各文書の進捗レポートで出典を確認できます。
