# Upstream candidates · 還元候補

[Policy](README.md) · [方針](README.ja.md) · [Reuse review](reuse.md) · [再利用の棚卸し](reuse.ja.md)

| ID | Local result · 手元の成果 | Proposed home · 提案先 | Status · 状態 |
| --- | --- | --- | --- |
| [U1](#u1) | [Utf8.decode_iff](../Spec/Utf8.lean) | Lean Init | Prototype · 試証済み |
| [U2](#u2) | [JsonData.member_smaller](../Impl/JsonData/Recursion.lean) | Lean Std | Prototype · 試証済み |
| [U3](#u3) | [Abnf.Codec.parse_iff](../Spec/Abnf/Codec/Basic.lean) | CSLib | Deferred · 保留 |
| [U4](#u4) | [Form.mem_readings](../Spec/Abnf/Source/Search.lean) | CSLib | Deferred · 保留 |
| [U5](#u5) | [Uri.mapM_iff](../Impl/UriLean/Normalization.lean) | Lean Init | Prototype · 試証済み |
| [U6](#u6) | [Sse.drive_pipe and Sse.drive_iff](../Impl/SseLean/Run.lean) | CSLib | Prototype · 試証済み |

On 2026-12-21 we tested U1 and U2 in isolation on Lean 4.37.1. Both used only the allowed axioms. Source searches covered [Lean](https://github.com/leanprover/lean4/tree/952a7c95d34eb3f585da0b1c14c5d4c34e6d5e9a/src), [Batteries](https://github.com/leanprover-community/batteries/tree/d733b2eca872d90737392186b2180126595e9420/Batteries) and related PR titles. Check for equivalent results again before proposing. No external submissions have been made.

2026-12-21 に U1・U2 を Lean 4.37.1 で個別に試証し、使用公理は許可範囲内でした。上記の Lean・Batteries のソースと関連 PR の表題を調査しました。提案前に同等の成果がないか再確認します。外部への投稿はまだありません。

**Before submission · 投稿前の確認**　Check the [Weblib license](../LICENSE), [third-party notices](../THIRD_PARTY_NOTICES.md) and authority to submit each result under the recipient's terms. 提案する成果ごとに Weblib のライセンスと第三者の権利表示を確認し、提案先の条件で投稿できるかを確かめます。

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

## U4

- [Strict source](../Spec/Abnf/Source.lean) and [indented excerpts](../Spec/Abnf/Notation.lean) use a typed grammar with recursion guarded by delimiters. Every finite interpretation appears in a prefix search bounded by input length. A search of [CSLib](https://github.com/leanprover/cslib/tree/f2d2f7df9244603c6473a12a37ed06e1898f8f91/Cslib/Computability) and [Mathlib](https://github.com/leanprover-community/mathlib4/blob/7181a04e98878d9c14ea94c3f07ef3e639b3945f/Mathlib/Computability/ContextFreeGrammar.lean) and their open grammar proposals found language and derivation models. This result also recovers semantic values. Revisit a general alphabet and a CSLib proposal when a second source notation needs this recursion pattern.
- 厳密な構文解析と抜粋の転記では、区切り文字に囲まれた再帰の探索深さを入力長で抑え、すべての解釈を列挙します。CSLib・Mathlib の言語や導出のモデルと比べ、解釈した値も得る点が異なります。別の記法で同じ再帰が必要になったら文字の型を一般化して CSLib への提案を再検討します。

## U5

- [URI normalization](../Impl/UriLean/Normalization.lean) uses `Option.mapM f x = some y ↔ Option.Rel R x y` for authority, user information, query and fragment when `f a = some b ↔ R a b`. The absent case succeeds with `none`. Failure on a present field rejects the key. An isolated proof and example used only Init on Lean 4.37.1. Checked the [Lean Option lemmas](https://github.com/leanprover/lean4/tree/c006fbbdd8dd2a0bbb44d8e41e2c2e2515fe325e/src/Init/Data/Option), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/06c742296d5384fce9a7c5487ff5fd95b3fb2700/Mathlib/Data/Option), Batteries and open proposals. Existing case lemmas suffice for the proof. Check interest in the relational statement versus specializing to the graph of `f` before submitting.
- authority、ユーザー情報、クエリ、フラグメントで同じ補題を使います。成分の欠落は成功した `none`、値があるのに変換できない場合は全体の失敗です。Lean 4.37.1 の Init だけで証明と例を確認しました。Lean・Mathlib・Batteries と公開中の提案を調べ、既存の各場合の補題を再利用しました。提案前に、関係を引数に取る形と関数のグラフに特化した形のどちらが良いか確認します。

## U6

- [Streaming SSE](../Impl/SseLean.lean) composes a byte decoder, a line scanner and an event processor. `drive_pipe` equates their fused run with successive passes, preserving both resumable states and every output in order. `drive_iff` lifts a single-step equivalence to [relational runs](../Spec/Sse/Run.lean). An isolated proof and example used only Init on Lean 4.37.1. [CSLib transducers](https://github.com/leanprover/cslib/blob/f2d2f7df9244603c6473a12a37ed06e1898f8f91/Cslib/Computability/Automata/DA/Transducer.lean) expose state and output separately. Checked Mathlib and open proposals as well. When another parser needs composition, relate the pair to `mtr` and `evalFrom` before proposing a general result.
- [SSE の受信処理](../Impl/SseLean.lean)では復号、行の切り出し、イベント処理を合成します。`drive_pipe` は二つの処理を一度に実行しても、それぞれの再開状態と出力順が保たれることを示します。`drive_iff` は 1 ステップの同値を入力列全体に拡張します。Lean 4.37.1 の Init だけで証明と例を確認し、CSLib、Mathlib と公開中の提案を調べました。次に別のパーサーでも合成が必要になったら、状態と出力を別に扱う CSLib の `mtr` と `evalFrom` に結びつけて提案を検討します。

## Updating this list · 記録の更新

Keep the ID stable. Add local consumers, the proposed statement, an upstream search and the next decision. Track a submission with a URL, then record the outcome and any version adopted here. For a deferral give a trigger to reopen it. Existing equivalents belong in the reuse review.

ID を維持し、利用箇所、提案する主張、上流の調査、次の判断を記載します。提案時は URL、決定後は結果と Weblib の採用版を追記します。保留時は再開条件を明記します。同等の成果が既にあれば再利用の棚卸しに記録します。
