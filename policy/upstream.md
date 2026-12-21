# Upstream candidates · 還元候補

[Policy](README.md) · [方針](README.ja.md) · [Reuse review](reuse.md) · [再利用の棚卸し](reuse.ja.md)

| ID | Local result · 手元の成果 | Proposed home · 提案先 | Status · 状態 |
| --- | --- | --- | --- |
| [U1](#u1) | [Utf8.decode_iff](../Spec/Utf8.lean) | Lean Init | Prototype · 試証済み |
| [U2](#u2) | [JsonData.member_smaller](../Impl/JsonData/Recursion.lean) | Lean Std | Prototype · 試証済み |
| [U3](#u3) | [Abnf.Codec.parse_iff](../Spec/Abnf/Codec/Basic.lean) | CSLib | Deferred · 保留 |

On 2026-12-21 we tested U1 and U2 in isolation on Lean 4.37.1. Both used only the allowed axioms. Source searches covered [Lean](https://github.com/leanprover/lean4/tree/952a7c95d34eb3f585da0b1c14c5d4c34e6d5e9a/src), [Batteries](https://github.com/leanprover-community/batteries/tree/d733b2eca872d90737392186b2180126595e9420/Batteries) and related PR titles. Check for equivalent results again before proposing. No external submissions have been made.

2026-12-21 に U1・U2 を Lean 4.37.1 で個別に試証し、使用公理は許可範囲内でした。上記の Lean・Batteries のソースと関連 PR の表題を調査しました。提案前に同等の成果がないか再確認します。外部への投稿はまだありません。

**Before submission · 投稿前の確認**　The [reviewed revision](https://github.com/langify-org/weblib/tree/2969281101e9431a6a567db52b1c68ea98382ace) has no root LICENSE file. Confirm each contribution's provenance and permission to submit it under the recipient's terms. 調査時点の Weblib にはルートに LICENSE ファイルがありません。各成果の出所と、提案先の条件で投稿できるかを確認します。

## U1

`String.fromUTF8? bytes = some s ↔ s.toUTF8 = bytes`

- [JSON wire](../Spec/JsonText/Wire.lean) and [URI percent decoding](../Spec/Uri/Percent.lean) use both directions. The proof works with implicit Init alone. Keep the RFC grammar equivalence in Weblib. Check naming and the preferred direction of the simplification rule with [Lean](https://github.com/leanprover/lean4/blob/master/CONTRIBUTING.md).
- JSON と URI の双方で使う復号の同値は、暗黙の Init だけで証明できます。RFC の文法との同値は Weblib に残し、Lean 側の命名と書き換え方向を確認します。

## U2

`(t : Std.TreeMap.Raw α β cmp) → (p : α × β) → p ∈ t.toList → sizeOf p.2 < sizeOf t`

- [Rendering JSON-RPC](../Impl/JsonRpcLean/Wire/Render.lean) and [converting Schema values](../Impl/JsonSchemaLean/Value.lean) recurse into children. The prototype takes `[SizeOf α]` and `[SizeOf β]` for types in `Type`, with only [Std.Data.TreeMap.Raw.Basic](https://github.com/leanprover/lean4/blob/v4.37.1/src/Std/Data/TreeMap/Raw/Basic.lean). It still uses the internal tree representation in the proof. Check whether the upstream lemma should cover dependent maps too.
- JSON-RPC と JSON Schema の再帰処理が利用します。キーと値を `Type` の任意の型に一般化し、それぞれの `SizeOf` を仮定しました。証明内部で木の内部表現を参照するため、依存型のマップも対象にするかを検討します。

## U3

- [Dates](../Spec/FullDate.lean) and [pointers](../Spec/JsonPointer/Derived.lean) use the same ABNF codec. A general parser would relate complete readings to language membership and require injective rendering for the reverse round trip. Revisit when there is a concrete second grammar formalism. Check [CSLib](https://github.com/leanprover/cslib/tree/9f38e78873843c91d6cdd65feb01e715844091e2/Cslib/Computability) and the existing [Mathlib bridge](../examples/Mathlib/Language.lean) then.
- 日付とポインターは同じ ABNF の仕組みを使っています。一般化するなら入力全体の受理と言語への所属を結び、値への往復には出力の単射性を条件とします。ABNF 以外で具体的な利用例が出たら、CSLib と既存の Mathlib 接続を再確認します。

## Updating this list · 記録の更新

Keep the ID stable. Add local consumers, the proposed statement, an upstream search and the next decision. Track a submission with a URL, then record the outcome and any version adopted here. For a deferral give a trigger to reopen it. Existing equivalents belong in the reuse review.

ID を維持し、利用箇所、提案する主張、上流の調査、次の判断を記載します。提案時は URL、決定後は結果と Weblib の採用版を追記します。保留時は再開条件を明記します。同等の成果が既にあれば再利用の棚卸しに記録します。
