# Weblib

[English](README.md) · [ドキュメント](docs/README.ja.md) · [Apache-2.0](LICENSE)

**Web 標準のための Mathlib**　*バイトからブラウザまで。*

Weblib は Web 標準の定義と定理を集めた Lean 4 ライブラリです。長期的には、Web を支えるすべての標準仕様を形式化し、その証明をアプリケーションの検証で再利用できるようにすることを目指しています。

## 動機

予約システムが過去の日付を受け付けないことを Lean で証明したとします。では、証明に使った日付は、クライアントが送ったバイト列からどう取り出したのでしょうか。

たとえば、リクエストの本文を [UTF-8（RFC 3629）](Spec/Utf8.lean) として復号し、日付を [RFC 3339 の `full-date`](docs/standards/date.ja.md) として読み取るとします。`2025-02-29` は書式には合いますが、暦にその日はありません。受信したバイト列まで保証を広げるには、復号や日付の検証にも仕様と証明が必要です。

こうした定義や証明の多くは、ドメインロジックから独立しています。数学者が定理を証明するたびに自然数を定義し直す必要はありません。Web アプリケーションを検証するたびに同じ RFC を形式化し直す手間も、同じように省けるはずです。

## どこまで形式化するのか

たとえば、ブラウザが `<img src="../logo.svg">` を読み込むとき、どの URL にリクエストを送り、どんな条件ならキャッシュを使えるでしょうか。これを証明するには、HTML、URL、Fetch、HTTP キャッシュの規則を組み合わせる必要があります。こうした規格をまたぐ問いに Lean で答えられるようにするのが目標です。

[認証・認可とセッション管理](docs/progress/targets.md#identity)も対象です。誰が予約を取り消せるかは予約サイトが決めます。ID トークンの宛先（`aud`）に自分のクライアント ID が含まれるかを確認する規則は、ほかのサイトでも使えます。

現在、Lean で [ABNF による文法記述](docs/standards/abnf.ja.md)、[URI の参照解決](docs/standards/addresses.ja.md)、[UTF-8 の検証](Spec/Utf8.lean)、[Server-Sent Events の解析](docs/standards/sse.ja.md)、[JSON の文法](docs/json/README.ja.md)などが使えます。以下は[長期的な対象一覧](docs/progress/targets.md)から、規格を策定団体・プロジェクト別に抜粋したものです。

| 団体・プロジェクト | 対象規格と原典 |
| --- | --- |
| IETF · Internet Standards | [IPv6 RFC 8200](https://www.rfc-editor.org/rfc/rfc8200.html) · [TCP RFC 9293](https://www.rfc-editor.org/rfc/rfc9293.html) · [DNS RFC 1034](https://www.rfc-editor.org/rfc/rfc1034.html) / [RFC 1035](https://www.rfc-editor.org/rfc/rfc1035.html) |
| IETF · HTTP | [HTTP Semantics RFC 9110](https://www.rfc-editor.org/rfc/rfc9110.html) · [Caching RFC 9111](https://www.rfc-editor.org/rfc/rfc9111.html) · [HTTP/1.1 RFC 9112](https://www.rfc-editor.org/rfc/rfc9112.html) · [HTTP/2 RFC 9113](https://www.rfc-editor.org/rfc/rfc9113.html) |
| IETF · QUIC | [QUIC RFC 9000](https://www.rfc-editor.org/rfc/rfc9000.html) · [HTTP/3 RFC 9114](https://www.rfc-editor.org/rfc/rfc9114.html) |
| IETF · OAuth / JOSE | [OAuth 2.0 RFC 6749](https://www.rfc-editor.org/rfc/rfc6749.html) · [PKCE RFC 7636](https://www.rfc-editor.org/rfc/rfc7636.html) · [OAuth セキュリティ指針 RFC 9700](https://www.rfc-editor.org/rfc/rfc9700.html) · [JWT RFC 7519](https://www.rfc-editor.org/rfc/rfc7519.html) |
| OpenID Foundation | [OpenID Connect Core 1.0](https://openid.net/specs/openid-connect-core-1_0.html) · [FAPI 2.0 Security Profile](https://openid.net/specs/fapi-security-profile-2_0-final.html) |
| FIDO Alliance | [CTAP 2.2](https://fidoalliance.org/specs/fido-v2.2-ps-20250714/fido-client-to-authenticator-protocol-v2.2-ps-20250714.html) |
| WHATWG | [URL](https://url.spec.whatwg.org/) · [Fetch](https://fetch.spec.whatwg.org/) · [HTML](https://html.spec.whatwg.org/multipage/) · [DOM](https://dom.spec.whatwg.org/) |
| W3C | [WebAuthn Level 3](https://www.w3.org/TR/2026/REC-webauthn-3-20260825/) · [CSS Syntax Level 3](https://www.w3.org/TR/css-syntax-3/) · [CSS Cascade Level 4](https://www.w3.org/TR/css-cascade-4/) · [WebAssembly Core 2](https://www.w3.org/TR/wasm-core-2/) |
| Ecma International · TC39 | [ECMAScript 2025 (ECMA-262)](https://tc39.es/ecma262/2025/) · [Intl (ECMA-402)](https://tc39.es/ecma402/2025/) |
| Unicode Consortium | [Unicode 17.0](https://www.unicode.org/versions/Unicode17.0.0/) |
| OpenAPI Initiative | [OpenAPI 3.1.1](https://spec.openapis.org/oas/v3.1.1.html) |
| GraphQL Specification Project | [GraphQL September 2025](https://spec.graphql.org/September2025/) |

[対象を選ぶ基準](policy/scope.ja.md)と、規格ごとの[着手状況・証明済みの範囲](#マイルストーン)を公開しています。

## 使用例　JSON-RPC 2.0 と JSON Schema を組み合わせる

ここでは、[挨拶を返すサーバー](examples/README.ja.md)を例に、複数の規格をアプリケーションで使う方法を見てみます。[JSON-RPC 2.0](https://www.jsonrpc.org/specification) が呼び出しと応答の形式を定め、アプリケーションは [JSON Schema 2020-12](docs/jsonschema/README.ja.md) で引数の条件を指定します。

`greet` が受け取るのは、空でない文字列の `name` フィールドだけを持つオブジェクトです。

```lean
def greet (v : input.Valid) : String := "Hello, " ++ (name v).val
```

`input.check` が成功すると、値と、その値がスキーマを満たす証明が得られます。これが `input.Valid` です。[Greeting.hasName](examples/Greeting.lean) は、この型のどの値についても `name` が存在し、文字列の長さが 1 以上であることを示します。`greet` でキーが見つからない場合を処理する必要はありません。

この定理の出発点は検証済みの値です。[JSON-RPC の参照実装](docs/jsonrpc/implementation.ja.md)には、サーバーの応答が規格で許されることを示す別の定理があります。その定理も、入力テキストの解析には `Lean.Json.parse` を信頼しています。

## 形式化は原典に忠実か

Lean は、実装が形式仕様を満たすという証明を検査できます。その形式仕様が原典の文章を正しく表しているかは、人間が判断します。

一部の操作では、形式仕様に対して参照実装の適合性を証明し、同じ入力を外部実装にも与えて結果を比較します。たとえば、JSON Pointer（RFC 6901）の `/~01` はどのキーを指すでしょうか。

```mermaid
flowchart TD
    RFC["RFC 6901 §4"] -->|形式化| Spec["Lean で定義した復号規則"]
    RFC -->|独立に実装| JS["JS デコーダー"]
    RFC -->|独立に実装| CPP["nlohmann/json"]
    Spec -->|全入力で一致を証明| Parser["Weblib のパーサー"]
    Parser -.-> Test["差分 PBT<br/>生成した入力で結果を比較"]
    JS -.-> Test
    CPP -.-> Test
    Test -->|不一致| Review["反例を原典と照合"]
```

1. **原典を読む。** [RFC 6901 §4](https://www.rfc-editor.org/rfc/rfc6901.html#section-4) では `~1` を `/` に置き換えた後で `~0` を `~` に置き換えます。したがってキーは `~1` です。順序を逆にすると `/` になり、別のキーを指します。
2. **実装と定義を結ぶ。** Weblib では、[文法から導いたパーサー](Spec/JsonPointer/Derived.lean)と[トークンを直接復号する関数](Spec/JsonPointer/Token.lean)が、Lean の任意の `String` に対して同じキー列を返すか、両方とも拒否することを証明しています。
3. **外部実装と比較する。** [差分プロパティベーステスト](Interop/README.ja.md)では、生成した文字列を Weblib、[JavaScript で独立に書いたデコーダー](Interop/JsonPointer/keys.mjs)、[C++ の nlohmann/json](Interop/JsonPointer/keys.cpp) に渡します。比較するのは受理・拒否と復号後のキー列までです。文書内に参照先が存在するかは調べません。

結果が一致しても、すべての実装が同じ箇所を読み違えた可能性は残ります。不一致があればテストは失敗します。反例を原典と照らし合わせて、形式化に誤りがあるのか、実装にバグがあるのか、規格が両方の振る舞いを許しているのかを調べます。

[比較結果](docs/progress/comparisons.md)では、生成した入力と公開テスト集の結果を分け、未対応のケースも示しています。[要件ごとの観測件数](docs/progress/rfc6901.md#requirements)から、その条件を既存実装、独立モデル、または両方のどれと比較したかをたどれます。

[比較の再現手順](Interop/README.ja.md) · [依存ライブラリと公理の監査](policy/trust.ja.md) · [規範ポリシー体系](policy/README.ja.md)

<!-- progress:start -->
## マイルストーン

**全 302 文書のうち 14 文書に棚卸し記録あり** · 現時点で 904 要件 · 525 操作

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
| [HTML](docs/progress/whatwg-html.md) · 未分類 1,238 節 | ? | ? | ? |
| ↳ [SSE · HTML §§9.2.5–9.2.6](docs/progress/whatwg-html.md#scopes) | 25/25 (100.0%) | 16/16 (100.0%) | 25/25 (100.0%) |
| [HTTP Semantics · RFC 9110](docs/progress/rfc9110.md) · 未分類 139 節 | ? | ? | ? |
| ↳ [Fields and media types · §§5–5.6.6, 8.3–8.3.3](docs/progress/rfc9110.md#scopes) | 54/54 (100.0%) | 50/50 (100.0%) | 54/54 (100.0%) |
| ↳ [Identifiers, targets and authoritative access · §§4, 7.1–2, 7.4](docs/progress/rfc9110.md#scopes) | 44/44 (100.0%) | 34/34 (100.0%) | 44/44 (100.0%) |
| ↳ [Versions, actors, messages and dates · §§2.5, 3.3–9, 5.6.7, 6, 7.5, 10.2.3](docs/progress/rfc9110.md#scopes) | 57/57 (100.0%) | 54/54 (100.0%) | 57/57 (100.0%) |
| ↳ [Selection, coding, language, length and location · §§3.2, 8.1–2, 8.4–7](docs/progress/rfc9110.md#scopes) | 35/35 (100.0%) | 33/33 (100.0%) | 35/35 (100.0%) |
| ↳ [Method semantics, retries and diagnostics · §§3.1, 7.6.2, 9, 10.2.1](docs/progress/rfc9110.md#scopes) | 64/64 (100.0%) | 56/56 (100.0%) | 64/64 (100.0%) |
| ↳ [Routing, forwarding, transformations and upgrades · §§7, 7.3, 7.6–8](docs/progress/rfc9110.md#scopes) | 46/46 (100.0%) | 40/40 (100.0%) | 46/46 (100.0%) |
| ↳ [Request and response context, transfer weights · §§10, 12.4.2](docs/progress/rfc9110.md#scopes) | 49/49 (100.0%) | 55/55 (100.0%) | 49/49 (100.0%) |
| ↳ [Status classes, success and redirection · §§15–15.4.9 except 15.3.7.1–3](docs/progress/rfc9110.md#scopes) | 65/65 (100.0%) | 52/52 (100.0%) | 65/65 (100.0%) |
| ↳ [Client and server errors · §§15.5–15.6.6](docs/progress/rfc9110.md#scopes) | 59/59 (100.0%) | 28/28 (100.0%) | 59/59 (100.0%) |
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
<summary>全 19 規格群の進捗</summary>

文書ごとに現在の段階を一つ数えます。同じ文書が複数の規格群に入ることがあります。

| 規格群 | 未着手 | 着手 | 形式化済み | 相互運用テスト済み | 計 |
| --- | ---: | ---: | ---: | ---: | ---: |
| [IETF · Internet Standards (STD)](docs/progress/targets.md#std) | 120 | 3 | 0 | 3 | 126 |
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
| [Dates, UUID, mail, language tags & pointers](docs/progress/targets.md#formats) | 2 | 4 | 0 | 0 | 6 |
| [JSON Schema 2020-12](docs/progress/targets.md#schema) | 0 | 2 | 0 | 0 | 2 |
| [JSON-RPC 2.0](docs/progress/targets.md#rpc) | 0 | 1 | 0 | 0 | 1 |
| [OpenAPI & GraphQL](docs/progress/targets.md#apis) | 2 | 0 | 0 | 0 | 2 |
| [Authentication, authorization & sessions](docs/progress/targets.md#identity) | 33 | 1 | 0 | 0 | 34 |

</details>

Spec は形式化した要件、Impl は証明付きの操作、Interop は既存実装や独立モデルと差分 PBT で比較した要件の割合です。分母は各文書の棚卸しに基づきます。部分対応は Spec の分子に含めません。

[集計方法](policy/coverage.ja.md) · [比較結果・公開テスト集](docs/progress/comparisons.md) · [全対象](docs/progress/targets.md)
<!-- progress:end -->

## 設計方針

URI と UUID の構文は異なりますが、どちらも [ABNF（RFC 5234）](docs/standards/abnf.ja.md) で記述できます。Weblib では「判定関数が受理する文字列は、文法が認める文字列とちょうど一致する」という性質を、規則の参照を有限に展開できる文法について一度証明しています。

```mermaid
flowchart TD
    Check["ABNF の判定と文法の一致<br/>Abnf.check_iff"]
    Check --> URI["URI · RFC 3986<br/>Uri.isUri_iff"]
    Check --> UUID["UUID · RFC 4122<br/>Uuid.isUuid_iff"]
```

[URI の構文判定](Spec/Uri/Grammar.lean)と [UUID の書式判定](Spec/Uuid.lean)の証明は、どちらも同じ定理 [`Abnf.check_iff`](Spec/Abnf/Decision.lean) をそれぞれの文法に適用するだけです。

[定義と定理の設計](docs/principles.ja.md) · [規格間の依存関係](docs/standards/README.ja.md)

## 収録している規格

| 規格 | Lean で定義した範囲 |
| --- | --- |
| [ABNF · RFC 5234 / 7405](docs/standards/abnf.ja.md) | 厳密な構文と導出、有限展開できる文法の型付きパーサー |
| [UTF-8 · RFC 3629](docs/standards/addresses.ja.md) | バイト列の文法と文字列の符号化 |
| [URI · RFC 3986](docs/standards/addresses.ja.md) | URI と参照の構文、解決、正規化、比較 |
| [SSE · HTML §§9.2.5–9.2.6](docs/standards/sse.ja.md) | バイト列の分割受信、イベントの解釈、分割方法によらないことの証明 |
| [日付 · RFC 3339 §§5.6–5.7](docs/standards/date.ja.md) | 年月日の書式と暦の条件 |
| [UUID · RFC 4122](Spec/Uuid.lean) | ハイフンで区切った十六進表記 |
| [JSON · RFC 8259](docs/json/README.ja.md) | テキストの文法、構文木、値の解釈 |
| [JSON Pointer · RFC 6901](docs/standards/addresses.ja.md) | キー列への復号と値の選択 |
| [相対 JSON Pointer · draft -01](Spec/JsonPointer/Relative.lean) | 階層数とその後に続く構文 |
| [JSON Schema · 2020-12](docs/jsonschema/README.ja.md) | 文書の評価と値の検証 |
| [JSON-RPC 2.0](docs/jsonrpc/README.ja.md) | 要求、通知、バッチで許される応答 |

## Lean で使う

Lean 4.37.1 のプロジェクトで `lakefile.toml` に次の依存関係を追加し、`lake update weblib` を実行します。

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "2d6223ec7c2b074bba227d643db3ff4f4e435371"
```

`import Weblib` で全分野の仕様と定理を読み込めます。必要な規格だけを読み込むこともできます。

JSON Pointer の例を実行し、既存の定理を 2 つ使って復号と符号化の関係を証明します。

```lean
import JsonPointer.Derived

#eval JsonPointer.Derived.parse "/~01"  -- some ["~1"]

example (s : String) (keys : List String) :
    JsonPointer.Derived.parse s = some keys ↔ JsonPointer.encode keys = s := by
  rw [JsonPointer.Derived.agree, JsonPointer.decode_iff]
```

任意の文字列 `s` とキー列 `keys` について、パーサーが `keys` を返すことと、`keys` を符号化した結果が `s` になることは同値です。

## ドキュメント

- [モジュールと定理の索引](docs/README.ja.md)
- [JSON Schema と JSON-RPC を組み合わせた実例](examples/README.ja.md)
- [規格の形式化に参加する](CONTRIBUTING.ja.md) · [ガバナンス](GOVERNANCE.ja.md) · [行動規範](CODE_OF_CONDUCT.ja.md)
- [規範ポリシー・依存審査・信頼境界](policy/README.ja.md) · [セキュリティポリシー](SECURITY.ja.md)

## ライセンス

Weblib 独自の形式仕様・証明・実装・ツール・文書には [Apache License 2.0](LICENSE) を適用します。規格から取り込んだ文法や外部テストデータには、それぞれの条件が適用されます。[第三者の権利表示](THIRD_PARTY_NOTICES.md)と各文書の進捗レポートで出典を確認できます。
