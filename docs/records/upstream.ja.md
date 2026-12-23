# 上流への還元候補

[ドキュメント](../README.ja.md) · [English](upstream.md) · [アーキテクチャと信頼境界](../../policy/trust.ja.md) · [再利用の棚卸し](reuse.ja.md)

| ID | 手元の成果 | 提案先 | 状態 |
| --- | --- | --- | --- |
| [U1](#u1) | [`Utf8.decode_iff`](../../Spec/Utf8.lean) | Lean Init | 試証済み（Prototype） |
| [U2](#u2) | [`JsonData.member_smaller`](../../Decide/JsonData/Recursion.lean) | Lean Std | 試証済み（Prototype） |
| [U3](#u3) | [`Abnf.Codec.parse_iff`](../../Spec/Abnf/Codec/Basic.lean) | CSLib | 保留（Deferred） |
| [U4](#u4) | [`Form.mem_readings`](../../Spec/Abnf/Source/Search.lean) | CSLib | 保留（Deferred） |
| [U5](#u5) | [`Uri.mapM_iff`](../../Decide/UriDecide/Normalization.lean) | Lean Init | 試証済み（Prototype） |
| [U6](#u6) | [`Sse.drive_pipe` と `Sse.drive_iff`](../../Decide/SseDecide/Run.lean) | CSLib | 試証済み（Prototype） |
| [U7](#u7) | [`Stops.unique`](../../Spec/Http/Span.lean) | Lean Init | 試証済み（Prototype） |

2026-12-21 に U1・U2 を Lean 4.37.1 で個別に試証し、使用公理はすべて許可範囲内でした。[Lean](https://github.com/leanprover/lean4/tree/952a7c95d34eb3f585da0b1c14c5d4c34e6d5e9a/src)・[Batteries](https://github.com/leanprover-community/batteries/tree/d733b2eca872d90737392186b2180126595e9420/Batteries) のソースと関連 PR の表題を調査しています。提案前に同等の成果が追加されていないか再確認します。外部への投稿はまだ行っていません。

**投稿前の確認。** [上流還元の規約](../../policy/trust.ja.md#汎用的な成果を還元する)に従い、提案する成果ごとに [Weblib のライセンス](../../LICENSE)と[第三者の権利表示](../../THIRD_PARTY_NOTICES.md)、および提案先の貢献条件のもとで投稿する権限を確認してください。自動エージェントによる外部投稿には人間の明示的な許可が必須です。

## U1

`String.fromUTF8? bytes = some s ↔ s.toUTF8 = bytes`

- [JSON のワイヤー表現](../../Spec/JsonText/Wire.lean)と [URI のパーセント復号](../../Spec/Uri/Percent.lean)の双方で両方向の同値を使います。暗黙の `Init` のみで証明可能です。RFC の文法との同値定理は Weblib に残し、[Lean](https://github.com/leanprover/lean4/blob/master/CONTRIBUTING.md) 側の命名規則と `simp` の書き換え方向を確認してから提案します。

## U2

`(t : Std.TreeMap.Raw α β cmp) → (p : α × β) → p ∈ t.toList → sizeOf p.2 < sizeOf t`

- [JSON-RPC の出力](../../examples/JsonRpcServer/Wire/Render.lean)と [JSON Schema の値変換](../../Decide/JsonSchemaDecide/Value.lean)の再帰停止性で利用します。試証版ではキーと値を `Type` の任意の型に一般化してそれぞれの `[SizeOf]` を仮定し、[`Std.Data.TreeMap.Raw.Basic`](https://github.com/leanprover/lean4/blob/v4.37.1/src/Std/Data/TreeMap/Raw/Basic.lean) のみを用いました。証明内部で木の内部表現を参照するため、依存型のマップも対象に含めるべきかを上流と確認します。

## U3

- [日付](../../Spec/FullDate.lean)と [JSON Pointer](../../Spec/JsonPointer/Derived.lean)が同じ ABNF コーデック機構を共有しています。一般化する場合は、入力全体の読み取りと言語への所属を結びつけ、逆方向の往復には出力の単射性を条件とします。ABNF 以外の二つ目の文法形式（具体的な利用先）が現れた段階で、[CSLib](https://github.com/leanprover/cslib/tree/9f38e78873843c91d6cdd65feb01e715844091e2/Cslib/Computability) と既存の [Mathlib 接続例](../../examples/Mathlib/Language.lean)を再確認します。

## U4

- [厳密な ABNF 原文読み取り](../../Spec/Abnf/Source.lean)と[字下げ付き抜粋記法](../../Spec/Abnf/Notation.lean)では、区切り文字でガードされた再帰を持つ型付き文法を使い、入力長で抑えられた接頭辞探索のなかに有限な全解釈を列挙しています。[CSLib](https://github.com/leanprover/cslib/tree/f2d2f7df9244603c6473a12a37ed06e1898f8f91/Cslib/Computability) や [Mathlib](https://github.com/leanprover-community/mathlib4/blob/7181a04e98878d9c14ea94c3f07ef3e639b3945f/Mathlib/Computability/ContextFreeGrammar.lean) および進行中の文法関連 PR を調査したところ、言語や導出木のモデルはありますが意味値まで同時に復元する点が異なります。別の記法で同じ再帰パターンが必要になった際にアルファベットを一般化して CSLib への提案を再検討します。

## U5

- [URI の正規化](../../Decide/UriDecide/Normalization.lean)では、`f a = some b ↔ R a b` のもとで `Option.mapM f x = some y ↔ Option.Rel R x y` を authority・ユーザー情報・クエリ・フラグメントに適用します。成分の欠落は成功した `none` となり、値が存在するのに変換に失敗した場合は全体を拒否します。Lean 4.37.1 の `Init` のみで独立した証明と例を確認し、[Lean の Option 補題](https://github.com/leanprover/lean4/tree/c006fbbdd8dd2a0bbb44d8e41e2c2e2515fe325e/src/Init/Data/Option)、[Mathlib](https://github.com/leanprover-community/mathlib4/tree/06c742296d5384fce9a7c5487ff5fd95b3fb2700/Mathlib/Data/Option)、Batteries、公開提案を調査しました。証明自体は既存の場合分け補題で足ります。提案前に一般の関係 `R` を取る形と関数 `f` のグラフに特化した形のどちらが望まれるか確認します。

## U6

- [SSE のストリーミング受信処理](../../Decide/SseDecide.lean)では、バイト復号器・行スキャナ・イベント処理器を合成しています。`drive_pipe` は融合実行と段階実行で再開可能な内部状態と全出力列の順序が一致することを示し、`drive_iff` は 1 ステップの同値を[関係的な実行列](../../Spec/Sse/Run.lean)へ持ち上げます。Lean 4.37.1 の `Init` のみで証明と例を確認し、[CSLib のトランスデューサ](https://github.com/leanprover/cslib/blob/f2d2f7df9244603c6473a12a37ed06e1898f8f91/Cslib/Computability/Automata/DA/Transducer.lean)（状態遷移と出力を分離して扱う `mtr` と `evalFrom`）および Mathlib を調査しました。次に別のストリーミングパーサーで合成が必要になった際、これらと関連付けて汎用補題を提案します。

## U7

- [パラメータの配置](../../Spec/Http/Layout.lean)と [MIME の継続行](../../Spec/Http/PartHeaders.lean)で使う。`x ++ y = u ++ v` で `x` と `u` の全要素が `p` を満たし、`y` と `v` は空か先頭が `p` を満たさなければ `x = u ∧ y = v`。[Init の補題](https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Data/List/TakeDrop.lean)で最大接頭辞を復元できる。[Mathlib](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/List/TakeDrop.lean) は `span` と `takeWhile`・`dropWhile` の組の一致を扱う。Batteries と未完了の提案の題名も確認した。Lean 4.37.1 の `Init` だけで証明と `[1,1,2]` の例を検証した。HTTP 以外の利用例が得られたら、一意性と分解のどちらを提案するか検討する。

## 記録の更新手順

各候補の ID（`U1`〜）を維持したまま、Weblib 内の利用箇所、一般化した主張、上流の調査結果、次の判断を追記します。提案時は外部 PR/Issue の URL を、決定後は結果と Weblib で採用したリビジョンを記録してください。保留する場合は再検討のトリガーを明記します。上流にすでに同等の補題が存在する場合は[再利用の棚卸し](reuse.ja.md)に記録します。
