# 上流への還元候補

[還元の方針](../../policy/trust.ja.md#汎用的な成果を還元する) · [English](upstream.md) · [再利用の棚卸し](reuse.ja.md)

| ID | 手元の成果 | 提案先 | 状態 |
| --- | --- | --- | --- |
| [U1](#u1) | [Utf8.decode_iff](../../Spec/Utf8.lean) | Lean Init | 試証済み |
| [U2](#u2) | [JsonData.member_smaller](../../Impl/JsonData/Recursion.lean) | Lean Std | 試証済み |
| [U3](#u3) | [Abnf.Codec.parse_iff](../../Spec/Abnf/Codec/Basic.lean) | CSLib | 保留 |
| [U4](#u4) | [Form.mem_readings](../../Spec/Abnf/Source/Search.lean) | CSLib | 保留 |
| [U5](#u5) | [Uri.mapM_iff](../../Impl/UriLean/Normalization.lean) | Lean Init | 試証済み |
| [U6](#u6) | [Sse.drive_pipe と Sse.drive_iff](../../Impl/SseLean/Run.lean) | CSLib | 試証済み |

2026-12-21 に U1・U2 を Lean 4.37.1 で個別に試証し、使用公理は許可範囲内でした。[Lean](https://github.com/leanprover/lean4/tree/952a7c95d34eb3f585da0b1c14c5d4c34e6d5e9a/src)・[Batteries](https://github.com/leanprover-community/batteries/tree/d733b2eca872d90737392186b2180126595e9420/Batteries) のソースと関連 PR の表題を調査しました。提案前に同等の成果がないか再確認します。外部への投稿はまだありません。

## U1

`String.fromUTF8? bytes = some s ↔ s.toUTF8 = bytes`

[JSON のバイト列](../../Spec/JsonText/Wire.lean)と [URI のパーセント復号](../../Spec/Uri/Percent.lean)でこの同値の両方向を使います。暗黙に読み込む Init だけで証明できます。RFC の文法との同値は Weblib に残し、[Lean](https://github.com/leanprover/lean4/blob/master/CONTRIBUTING.md) 側の命名と単純化規則の書き換え方向を確認します。

## U2

`(t : Std.TreeMap.Raw α β cmp) → (p : α × β) → p ∈ t.toList → sizeOf p.2 < sizeOf t`

[JSON-RPC の出力](../../Impl/JsonRpcLean/Wire/Render.lean)と [JSON Schema の値の変換](../../Impl/JsonSchemaLean/Value.lean)で子要素を再帰的に処理します。試証ではキーと値を `Type` の任意の型に一般化し、`[SizeOf α]` と `[SizeOf β]` を仮定しました。import は [Std.Data.TreeMap.Raw.Basic](https://github.com/leanprover/lean4/blob/v4.37.1/src/Std/Data/TreeMap/Raw/Basic.lean) だけです。証明では木の内部表現を参照しています。上流の補題で依存型のマップも対象にするかを検討します。

## U3

[日付](../../Spec/FullDate.lean)と [JSON Pointer](../../Spec/JsonPointer/Derived.lean) は同じ ABNF コーデックを使います。一般化するなら入力全体の解析と言語への所属を結び、値への往復には出力の単射性を条件とします。ABNF 以外の文法で具体的な利用例が出たら、[CSLib](https://github.com/leanprover/cslib/tree/9f38e78873843c91d6cdd65feb01e715844091e2/Cslib/Computability) と既存の [Mathlib 接続](../../examples/Mathlib/Language.lean)を再確認します。

## U4

[厳密な構文解析](../../Spec/Abnf/Source.lean)と[字下げした抜粋の転記](../../Spec/Abnf/Notation.lean)は、区切り文字で再帰を制約した型付き文法を使います。入力長を上限に接頭辞を探索すると、有限の解釈がすべて得られます。[CSLib](https://github.com/leanprover/cslib/tree/f2d2f7df9244603c6473a12a37ed06e1898f8f91/Cslib/Computability)・[Mathlib](https://github.com/leanprover-community/mathlib4/blob/7181a04e98878d9c14ea94c3f07ef3e639b3945f/Mathlib/Computability/ContextFreeGrammar.lean) と進行中の文法に関する提案を調べ、言語や導出のモデルを確認しました。今回の成果は解釈した値も返します。別の記法で同じ再帰が必要になったら文字の型を一般化して CSLib への提案を再検討します。

## U5

[URI の正規化](../../Impl/UriLean/Normalization.lean)では、`f a = some b ↔ R a b` のとき `Option.mapM f x = some y ↔ Option.Rel R x y` となることを authority、ユーザー情報、クエリ、フラグメントに使います。成分の欠落は `none` を返す成功、値があるのに変換できない場合はキー全体の失敗です。Lean 4.37.1 の Init だけで証明と例を確認しました。[Lean の Option の補題](https://github.com/leanprover/lean4/tree/c006fbbdd8dd2a0bbb44d8e41e2c2e2515fe325e/src/Init/Data/Option)、[Mathlib](https://github.com/leanprover-community/mathlib4/tree/06c742296d5384fce9a7c5487ff5fd95b3fb2700/Mathlib/Data/Option)、Batteries と公開中の提案を調べ、既存の各場合の補題を再利用しました。提案前に、関係を引数に取る形と関数 `f` のグラフに特化した形のどちらが望まれるか確認します。

## U6

[SSE の受信処理](../../Impl/SseLean.lean)ではバイト列の復号、行の切り出し、イベント処理を合成します。`drive_pipe` は二つの処理を一度に実行した結果と順に実行した結果が一致し、それぞれの再開状態と全出力の順序が保たれることを示します。`drive_iff` は 1 ステップの同値を[入力列全体の実行関係](../../Spec/Sse/Run.lean)に拡張します。Lean 4.37.1 の Init だけで証明と例を確認しました。[CSLib の変換器](https://github.com/leanprover/cslib/blob/f2d2f7df9244603c6473a12a37ed06e1898f8f91/Cslib/Computability/Automata/DA/Transducer.lean)は状態と出力を別に扱います。Mathlib と公開中の提案も調べました。次に別のパーサーでも合成が必要になったら、状態と出力の組を `mtr` と `evalFrom` に結びつけて一般化した定理の提案を検討します。
