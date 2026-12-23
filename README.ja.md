# Weblib

[English](README.md) · [ドキュメント](docs/README.ja.md) · [Apache-2.0](LICENSE)

**Web 標準のための Mathlib**　*バイトからブラウザまで。*

Weblib は Web 標準の形式仕様・定理・カーネル同値検査済みの決定手続き（`↔`）を集めた Lean 4 ライブラリです。長期的には Web を支えるすべての標準仕様を形式化し、アプリケーション検証でその証明を（何が保証され、どこに境界があるかまで含めて）信頼して再利用できるようにすることを目指しています。

## 動機

予約システムが過去の日付を受け付けないことを Lean で証明したとします。では、証明に使った日付は、クライアントが送ったバイト列からどう取り出したのでしょうか。

たとえば、リクエストの本文を [UTF-8（RFC 3629）](Spec/Utf8.lean) として復号し、日付を [RFC 3339 の `full-date`](docs/standards/date.ja.md) として読み取るとします。`2025-02-29` は書式には合いますが、暦にその日はありません。受信したバイト列まで保証を広げるには、復号や日付の検証にも仕様と証明が必要です。

こうした定義や証明の多くは、ドメインロジックから独立しています。数学者が定理を証明するたびに自然数を定義し直す必要はありません。Web アプリケーションを検証するたびに同じ RFC を形式化し直す手間も、同じように省けるはずです。

## 全体構造と信頼モデル

形式仕様ライブラリが本当に使えるかどうかは、初見の利用者・時間を置いて見返す開発者・事前文脈を持たない AI エージェントの誰もが、**「何が機械的に保証され、何が実在の外部実装と突き合わされており、どこから先が人間の確認境界なのか」** を素で見て検証できるかにかかっています。Weblib はリポジトリを中核の 3 層と独立した利用例（`examples/`）に分離しています。

```mermaid
flowchart LR
    Src["版固定された原典<br/>SHA-256 と全節見出し"] -->|"要件の棚卸し"| Spec["Spec/ (import Weblib)<br/>純粋な型・Prop 関係・定理"]
    Spec <-->|"カーネル検査済み ↔<br/>(片方向の強い実装を禁止)"| Decide["Decide/ (import WeblibDecide)<br/>実行可能な決定手続き (#eval)"]
    Decide <-->|"差分 PBT<br/>(固定シード 20261221)"| Interop["Interop/ & policy/peers.json<br/>Nix 固定された実在の外部実装"]
    Interop -->|"不一致の分離"| Div["構造化 divergences<br/>最小再現入力 + Spec 定理"]
    Spec -->|"片方向の適合証明"| Ex["examples/<br/>応用サンプル (カバレッジ対象外)"]
```

1. **Lean カーネルと CI が機械的に保証していること（[`[論理的保証]`](policy/README.ja.md#規則の認識論的-3-区分aiレビュアー共通の前提)）**
   - **公理と層境界の隔離:** [`WeblibAudit.lean`](tools/WeblibAudit.lean) が `Spec/` と `Decide/` の全宣言について `sorry` 不使用と許可公理（`propext`・`Classical.choice`・`Quot.sound` のみ）を検査し、CI は `Decide/`・`Interop/`・`examples/` を削除した環境で `Spec/` を単独ビルドします。
   - **「仕様より強い実装」による抜け穴の遮断（`↔`）:** 外部照合を走らせる実装が `Spec` より厳しい片方向実装（`Impl ⊊ Spec`）だと、`Spec` が緩くても外部実装と一致して見えてしまいます。Weblib は独立した実装カバレッジ率（`Impl %`）を持たず、`decisions` に登録されるすべての橋渡し定理について、空虚・未参照の `Prop` 仮定がない `LHS ↔ RHS` であり、片辺の `Decide/` 関数と他辺の純粋な `Spec/` 述語が分離されていることをカーネルの型構文木上で検査します（依存証明引数がある場合はレポートの `Domain condition` に明示し、1 つの裁量に決め打ちした応用コードは `examples/` に分離します）。
   - **原典と分母のピン固定:** 採用した版の SHA-256 と全見出し構造を照合し、未分類（`pending`）の節が 1 つでも残る文書は全体の割合を `?` とします。プロトコル外の UI・運用散文を `exclude` する際は理由を必須とし、CI サマリーで件数の増減を監視します。
2. **外部実装との照合で確かめていること（[`Interop/`](Interop/README.ja.md)・[`policy/peers.json`](policy/peers.json)）**
   - 差分プロパティベーステスト（差分 PBT）は、`↔` 検証済みの決定手続きを Nix でハッシュ固定した第三者実装（Go `net/http`・`mime`、Node.js 標準実装、CPython `email`・`urllib`、`uriparser`、Guava、`h11`、`eventsource-parser`、`nlohmann/json`、Python `abnf`）と突き合わせます。リポジトリ内の自作モデル（`model`）は `Interop` カバレッジに一切加算しません（`0%`）。
   - **`Interop < 100%` と非ゼロの相違が健全である理由:** 原典には後方互換条件・抽象合成則・`SHOULD` 推奨など、外部ライブラリの単体 API では観測できない条文が含まれるため、水増しをしなければ `Interop` は自然に 100% 未満になります。また実在の実装と食い違った場合も `Spec` を弱めたり生成器で隠したりせず、最小再現入力と `Spec` 定理を揃えた `divergences` として「相手実装のバグ（`Peer bug`）」か「別規格・回復プロファイルの契約差（`Separate contract`：MIME RFC 2045/2231 や WHATWG Fetch と HTTP RFC 9110 の差など）」に分類して公開します。
3. **機械検査の外側に残る境界（[`[残存する穴]`](policy/trust.ja.md#残存する-5-つの穴機械検査が閉じない監査境界)）**
   - CI の通過は意味的な完全性の証明ではありません。① `Decide/` の外側にある JSON/JS 比較アダプタでのフィールド落ち、② 条文と `spec` 述語の粒度ズレ、③ `Spec` と `Decide` が同じ誤読をしていて生成器が到達しない境界入力、④ 複数の出力を許す裁量条文（`MAY`）で正例一致（`Peer ⊆ Spec`）だけでは「`Spec` の緩すぎ」を検出できない非対称性、⑤ 観測不能条文や単一比較相手との共通誤読の 5 点は、直接の条文・コード監査が必要です。利用者が依存する範囲を自分で確認できるよう、[`docs/progress/`](docs/progress/targets.md) の各レポートで全要件から Lean 宣言と観測件数へ直接リンクしています。

[信頼境界と残存する 5 つの穴](policy/trust.ja.md) · [規範ポリシーと規則の 3 区分](policy/README.ja.md) · [外部照合の再現手順](Interop/README.ja.md)

<!-- progress:start -->
## カバレッジとマイルストーン

**全 300 文書のうち 14 文書に棚卸し記録あり** · 特定済み 353/531 要件を形式化 · 観測可能 136/519 要件を外部実装と照合 · 審査済み外部実装 9 種 · 定理付き相違 25 件（バグ 6 · 別契約 19）

<picture>
  <source media="(max-width: 540px)" srcset="docs/progress/dashboard.ja.compact.svg">
  <img src="docs/progress/dashboard.ja.svg" width="800" alt="特定済み要件のカバレッジと外部実装照合。全件の数値とリンクはすぐ下の表にあります。">
</picture>

チャートは Spec カバレッジ上位 12 件の規格・スコープを表示しています。

| 規格 / スコープ | Spec | Interop | 照合実装と検出されたズレ |
| --- | ---: | ---: | --- |
| [ABNF · RFC 5234](docs/progress/rfc5234.md) | 18/18 (100.0%) | 17/17 (100.0%) | 1 実装 · バグ 1 |
| [ABNF string literals · RFC 7405](docs/progress/rfc7405.md) | 3/3 (100.0%) | 3/3 (100.0%) | 1 実装 · 相違 0 |
| [HTML](docs/progress/whatwg-html.md) · 未分類 1,238 節 | ? | ? | 4 実装 · 相違 0 |
| ↳ [SSE · HTML §§9.2.5–9.2.6](docs/progress/whatwg-html.md#scopes) | 25/25 (100.0%) | 25/25 (100.0%) | 4 実装 · 相違 0 |
| [HTTP Semantics · RFC 9110](docs/progress/rfc9110.md) · 未分類 285 節 | ? | ? | 6 実装 · バグ 3 · 契約差 19 |
| ↳ [Fields · §5](docs/progress/rfc9110.md#scopes) | 68/68 (100.0%) | 27/68 (39.7%) | 6 実装 · バグ 2 · 契約差 11 |
| ↳ [Content-Type · §8.3](docs/progress/rfc9110.md#scopes) | 31/32 (96.9%) | 16/32 (50.0%) | 5 実装 · バグ 1 · 契約差 8 |
| [JSON · RFC 8259](docs/progress/rfc8259.md) | 16/19 (84.2%) | 0/18 (0.0%) | 公開テスト集 |
| [JSON Pointer · RFC 6901](docs/progress/rfc6901.md) | 9/12 (75.0%) | 3/12 (25.0%) | 1 実装 · 相違 0 |
| [JSON Schema Core](docs/progress/core.md) | 57/131 (43.5%) | 0/123 (0.0%) | 公開テスト集 |
| [JSON Schema Validation](docs/progress/validation.md) | 45/88 (51.1%) | 0/87 (0.0%) | 公開テスト集 |
| [JSON-RPC](docs/progress/rpc.md) | 18/25 (72.0%) | 0/24 (0.0%) | 独立モデルのみ（Interop 0%） |
| [Relative JSON Pointer](docs/progress/relative.md) | 2/11 (18.2%) | 0/11 (0.0%) | 公開テスト集 |
| [Timestamps · FullDate · RFC 3339](docs/progress/rfc3339.md) | 3/15 (20.0%) | 0/15 (0.0%) | 公開テスト集 |
| [URI · RFC 3986](docs/progress/rfc3986.md) | 53/53 (100.0%) | 45/53 (84.9%) | 3 実装 · バグ 2 |
| [UTF-8 · RFC 3629](docs/progress/rfc3629.md) | 4/10 (40.0%) | 0/10 (0.0%) | — |
| [UUID · RFC 4122](docs/progress/rfc4122.md) | 1/21 (4.8%) | 0/21 (0.0%) | 公開テスト集 |

↳ は大きな規格内で分類が完了した節スコープの集計です。未分類の節が残る範囲の割合は ? で示します。

<details>
<summary>全 19 規格群の対象一覧（300 文書）</summary>

文書ごとに現在の段階を一つ数えます。同じ文書が複数の規格群に入ることがあります。

| 規格群 | 未着手 | 着手 | 形式化済み | 相互運用テスト済み | 計 |
| --- | ---: | ---: | ---: | ---: | ---: |
| [IETF · Internet Standards (STD)](docs/progress/targets.md#std) | 120 | 3 | 1 | 2 | 126 |
| [IETF · HTTP · httpbis](docs/progress/targets.md#httpbis) | 33 | 1 | 0 | 0 | 34 |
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
| [Authentication, authorization & sessions](docs/progress/targets.md#identity) | 33 | 1 | 0 | 0 | 34 |

</details>

Spec は形式化が完了したプロトコル要件（部分対応は 0 計上）、Interop は `↔` 同値が機械検査された決定手続きを通じて審査済み外部実装と差分 PBT で照合した要件の割合です（独立モデルのみの照合は 0% 計上。外部 API の入出力に現れない条文がある規格では Interop が 100% 未満になるのが自然な姿です）。

[集計方法](policy/coverage.ja.md) · [比較結果・公開テスト集](docs/progress/comparisons.md) · [全対象](docs/progress/targets.md)
<!-- progress:end -->

## Lean で使う

Lean 4.37.1 のプロジェクトで `lakefile.toml` に次の依存関係を追加し、`lake update weblib` を実行します。

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "5017069360788a63db10e9745f5ff909ff013e73"
```

- `import Weblib` で全分野の純粋な仕様と定理（`Spec/`）を読み込めます（`import Http` や `import Uri` のように個別の規格だけを読み込むこともできます）。
- `import WeblibDecide`（または `import HttpDecide`・`import UriDecide`・`import JsonSchemaDecide` など）を使うと、`Spec/` との双方向同値（`↔`）が検査された決定手続き（`Decide/`）を `#eval` や実行時チェックに利用できます。

```lean
import JsonPointer.Derived

#eval JsonPointer.Derived.parse "/~01"  -- some ["~1"]

example (s : String) (keys : List String) :
    JsonPointer.Derived.parse s = some keys ↔ JsonPointer.encode keys = s :=
  JsonPointer.Derived.parse_iff s keys
```

任意の文字列 `s` とキー列 `keys` について、文法から導出したパーサーが `keys` を返すことと、`keys` を符号化した結果が `s` になることは同値です（[RFC 6901 §4](https://www.rfc-editor.org/rfc/rfc6901.html#section-4) は `~1` → `/` の置換後に `~0` → `~` を置換するため、`/~01` は `["/"]` ではなく `["~1"]` に復号されます）。

## 規格をまたぐ設計と組み合わせ例

Weblib は共通の理論を切り出し、規格間およびアプリケーションへの証明の合成を容易にしています。

- **共通の文法判定基盤:** URI と UUID の構文は異なりますが、どちらも [ABNF（RFC 5234）](docs/standards/abnf.ja.md) で記述できます。有限展開可能な文法に対する [`Abnf.check_iff`](Spec/Abnf/Decision.lean) を一度証明し、[URI の構文判定](Spec/Uri/Grammar.lean)（`Uri.isUri_iff`）と [UUID の書式判定](Spec/Uuid.lean)（`Uuid.isUuid_iff`）の双方でそのまま適用しています。
- **複数規格を組み合わせたアプリケーション検証:** [挨拶サーバーの実例](examples/README.ja.md)では、[JSON-RPC 2.0](docs/jsonrpc/README.ja.md) が要求・応答の枠組みを定め、[JSON Schema 2020-12](docs/jsonschema/README.ja.md)（`JsonSchemaDecide` の `input.check`）が引数を検証します。検証成功時に得られる `input.Valid` 型に対して [`Greeting.hasName`](examples/Greeting.lean) が空でない `name` フィールドの存在を保証し、応用サンプルの[逐次 JSON-RPC サーバー](examples/JsonRpcServer.lean)が `Spec/JsonRpc` への適合性を示します（テキスト解析に `Lean.Json.parse` を用いる前提も明示しています）。
- **分野別ガイド:** [ABNF](docs/standards/abnf.ja.md) · [UTF-8・URI・JSON Pointer](docs/standards/addresses.ja.md) · [HTTP Semantics（§§5, 8.3）](docs/standards/http.ja.md) · [Server-Sent Events](docs/standards/sse.ja.md) · [RFC 3339 日付](docs/standards/date.ja.md) · [JSON](docs/json/README.ja.md) · [JSON Schema](docs/jsonschema/README.ja.md) · [JSON-RPC](docs/jsonrpc/README.ja.md) · [定義と定理の設計](docs/principles.ja.md) · [規格間の依存関係](docs/standards/README.ja.md)

## 長期的な対象領域

ブラウザが `<img src="../logo.svg">` を読み込むときにどの URL へリクエストを送り、いつキャッシュを再利用できるか —— あるいは OAuth / OpenID Connect フローで宛先（`aud`）や PKCE の検証規則をエンドポイント横断でどう組み合わせるか。こうした規格横断の問いに Lean で答えられるよう、[全 300 文書の追跡対象](docs/progress/targets.md)（[選定基準](policy/scope.ja.md)）を段階的に形式化していきます。

| 団体・領域 | 主な対象規格 |
| --- | --- |
| IETF · 基盤・トランスポート | [IPv6 RFC 8200](https://www.rfc-editor.org/rfc/rfc8200.html) · [TCP RFC 9293](https://www.rfc-editor.org/rfc/rfc9293.html) · [DNS RFC 1034](https://www.rfc-editor.org/rfc/rfc1034.html) / [RFC 1035](https://www.rfc-editor.org/rfc/rfc1035.html) · [QUIC RFC 9000](https://www.rfc-editor.org/rfc/rfc9000.html) |
| IETF · HTTP | [HTTP Semantics RFC 9110](https://www.rfc-editor.org/rfc/rfc9110.html) · [Caching RFC 9111](https://www.rfc-editor.org/rfc/rfc9111.html) · [HTTP/1.1 RFC 9112](https://www.rfc-editor.org/rfc/rfc9112.html) · [HTTP/2 RFC 9113](https://www.rfc-editor.org/rfc/rfc9113.html) · [HTTP/3 RFC 9114](https://www.rfc-editor.org/rfc/rfc9114.html) |
| 認証・認可（IETF / OpenID / FIDO） | [OAuth 2.0 RFC 6749](https://www.rfc-editor.org/rfc/rfc6749.html) · [PKCE RFC 7636](https://www.rfc-editor.org/rfc/rfc7636.html) · [OAuth セキュリティ指針 RFC 9700](https://www.rfc-editor.org/rfc/rfc9700.html) · [JWT RFC 7519](https://www.rfc-editor.org/rfc/rfc7519.html) · [OpenID Connect Core 1.0](https://openid.net/specs/openid-connect-core-1_0.html) · [CTAP 2.2](https://fidoalliance.org/specs/fido-v2.2-ps-20250714/fido-client-to-authenticator-protocol-v2.2-ps-20250714.html) |
| WHATWG & W3C | [URL](https://url.spec.whatwg.org/) · [Fetch](https://fetch.spec.whatwg.org/) · [HTML](https://html.spec.whatwg.org/multipage/) · [DOM](https://dom.spec.whatwg.org/) · [WebAuthn Level 3](https://www.w3.org/TR/2026/REC-webauthn-3-20260825/) · [CSS Syntax 3](https://www.w3.org/TR/css-syntax-3/) · [WebAssembly Core 2](https://www.w3.org/TR/wasm-core-2/) |
| 言語・Unicode・API | [ECMAScript 2025](https://tc39.es/ecma262/2025/) · [Unicode 17.0](https://www.unicode.org/versions/Unicode17.0.0/) · [OpenAPI 3.1.1](https://spec.openapis.org/oas/v3.1.1.html) · [GraphQL September 2025](https://spec.graphql.org/September2025/) |

## ドキュメント

- [モジュールと定理の索引](docs/README.ja.md)
- [JSON Schema と JSON-RPC を組み合わせた実例](examples/README.ja.md)
- [規格の形式化に参加する](CONTRIBUTING.ja.md) · [ガバナンス](GOVERNANCE.ja.md) · [行動規範](CODE_OF_CONDUCT.ja.md)
- [規範ポリシー・規則の 3 区分・信頼境界](policy/README.ja.md) · [セキュリティポリシー](SECURITY.ja.md)

## ライセンス

Weblib 独自の形式仕様・証明・決定手続き・ツール・文書には [Apache License 2.0](LICENSE) を適用します。規格から取り込んだ文法や外部テストデータには、それぞれの条件が適用されます。[第三者の権利表示](THIRD_PARTY_NOTICES.md)と各文書の進捗レポートで出典を確認できます。
