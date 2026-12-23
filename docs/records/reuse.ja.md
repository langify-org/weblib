# Weblib の再利用の棚卸し

[ドキュメント](../README.ja.md) · [English](reuse.md) · [アーキテクチャと信頼境界](../../policy/trust.ja.md) · [還元候補](upstream.ja.md) · [規格ごとの進捗](../progress/targets.md)

2026-12-21 に [2969281](https://github.com/langify-org/weblib/tree/2969281101e9431a6a567db52b1c68ea98382ace) の Spec 9 分野と Impl 4 分野を対象に、代表的な定義と利用箇所を照合しました。Lean 4.37.1 で調査した時点の判断です。現在の外部 Lean 依存は [審査記録](../../policy/lean.json) と [Lake のロック](../../lake-manifest.json) で確認できます。

## 最初に再利用を検討する箇所

**Batteries に同じ補題があります。** [`JsonText.Model.defined`](../../Spec/JsonText/Model.lean) は、リストの全要素を解釈できることと `mapM` の成功が同値であることを使います。手元の `mapM_defined` は [`List.isSome_mapM`](https://github.com/leanprover-community/batteries/blob/18769424d1fbdc9c879be31a1c59d2f3aa5622b1/Batteries/Data/List/Lemmas.lean#L360) で置換できました。

別の作業コピーで[依存審査の登録例](../../policy/trust.ja.md#lake-パッケージを追加更新削除する)を用い、`Batteries.Data.List.Lemmas` を import しました。非公開補題を削除し、呼び出し 2 箇所を置換すると、Nix の Spec 単独検査、全証明の監査、比較スイート 5 件が通りました。今回は短い補題 1 件のために全利用者の依存を増やすのを見送りました。Batteries を導入する際はこの置換も行います。

**Spec で Mathlib と CSLib を併用できました。** 別の作業コピーで [Mathlib v4.37.1](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Computability/Language.lean)、[CSLib v4.37.1](https://github.com/leanprover/cslib/blob/96d264a41f1584f752bfc3f1542e13349eed8526/Cslib/Computability/Automata/EpsilonNA/OfRegularExpression.lean) と推移依存 8 件を固定しました。[ABNF と Mathlib の接続例](../../examples/Mathlib/Language.lean)の選択・連接・繰り返しの定理と、CSLib の `RegularExpression.language_toEpsilonNA` を使う定理を加え、Nix の Spec 単独ビルドと公理監査が通りました。Mathlib の import には Lean のモジュールシステムを推奨する警告が出ました。CSLib の定理の対象は正規表現です。再帰を含む ABNF に適用するには、変換できる範囲を別途証明する必要があります。

## 分野ごとの判断

| 対象 | 再利用するもの・残す境界 |
| --- | --- |
| [Abnf](../../Spec/Abnf.lean) | 言語演算には上記の接続例を使う。再帰的な参照や曖昧な選択を含む導出関係と、値を返す [Codec](../../Spec/Abnf/Codec/Basic.lean) の契約を区別する |
| [Abnf.Source](../../Spec/Abnf/Source.lean) | 厳密な規則列と `abnf%` が同じ読み取り処理を共有する。字下げと改行を補正するのは抜粋だけ。解析途中の選択肢を保持する理由は[型の選択](../standards/reuse.ja.md)を参照 |
| [Abnf.Decimal](../../Spec/Abnf/Decimal.lean) | Lean 4.37.1 の `String.toNat?` は `1_000` を許す。1 桁以上の ASCII 数字列には `parse_iff`、`*DIGIT` には `star_iff` を使う。[SSE の待ち時間](../../Spec/Sse/Events.lean)は数値が必須で、[URI のポート](../../Spec/Uri/Authority.lean)は空でもよい。[JSON の数値](../../Spec/JsonText/Number.lean)は独自の構文を確認した後の桁の計算を共有する |
| [FullDate](../../Spec/FullDate.lean) | ABNF で桁数を、`Std.Time.PlainDate` で暦を扱う。2 月 30 日にも綴りはある |
| [Uuid](../../Spec/Uuid.lean) | 表記の判定には既存の `Abnf.check_iff` を使う。UUID の生成や版の意味は含めない |
| [Utf8](../../Spec/Utf8.lean) | `ByteArray.validateUTF8` と構文の一致を再利用する。文字列への復号の補題は還元候補 |
| [Uri](../../Spec/Uri/Grammar.lean) | 汎用のポートは文字列のまま保持する。[ポートの例](../../examples/Porting/Port.lean)で接続先を表す型との差を確認する |
| [Http](../standards/http.ja.md) | 型付き ABNF をメディアタイプと日時に再利用。暦には `Std.Time.PlainDate`、パラメータの同値性には `List.Perm` を使う。下記の比較を参照 |
| [Sse](../../Spec/Sse.lean) | 送信側は ABNF と `Utf8.decode_iff` を再利用する。受信時は `80 80` を二つの U+FFFD に置換する。Lean 4.37.1 の `String.fromUTF8Lossy` は一つにまとめる |
| [JsonPointer](../../Spec/JsonPointer/Derived.lean) | ABNF と [`List.splitOn` を使う復号](../../Spec/JsonPointer/Token.lean)の一致を利用する。`~01` の復号結果は `~1` |
| [JsonText](../../Spec/JsonText/Model.lean) | 上記の Batteries 候補。重複キーや単独サロゲートを残し、解釈時に受信条件を適用する |
| [JsonRpc](../../Spec/JsonRpc/Batch/Permutation.lean) | `List.Perm` で応答 ID の重複回数を保つ。通知への無応答はプロトコルで規定する |
| [JsonSchema](../../Spec/JsonSchema/Equality.lean) | `Rat` と `List.mergeSort` を利用。オブジェクトの順序と配列の順序を区別し、[形式判定](../../Spec/JsonSchema/Formats.lean)を各規格から再利用する |
| [JsonData](../../Decide/JsonData/Recursion.lean) | 木の子要素に関する停止性の補題を JSON-RPC と JSON Schema で共有。一般化は還元候補 |
| [JsonTextDecide](../../Decide/JsonTextDecide/Parser.lean) | トークン列から順序と重複を保つ木を得る。辞書に変換する `Lean.Json` はこの段階には使わない |
| [JsonRpcDecide](../../examples/JsonRpcServer/Wire/Render.lean) | 値に `Lean.Json` を利用。出力の証明は [Printed](../../examples/JsonRpcServer/Wire/Printed.lean) が定める範囲で読む |
| [JsonSchemaDecide](../../Decide/JsonSchemaDecide/Correctness.lean) | `List.countP` の補題と仕様の `satisfies_congr` を利用。キーワードごとの対応は Weblib に残す |

[Interop](../../Interop/WeblibInterop.lean) には [Plausible](https://github.com/leanprover-community/plausible/tree/a8bf4891aaf66ddc65658bd750547a9bf92d24e9) の生成・縮小機能を検討できます。外部プロセスとの比較、失敗の再現、観測条件別の件数は引き続き必要です。ここでは置換を試していません。

## HTTP の再利用調査（2026-12-22）

- Lean 4.37.1 の `Std.Http.Header.Name.ofString?` は `" x-tESt "` を `"x-test"` として受け付ける。`Value.ofString?` は `"\ra\n"` の端の改行を取り除く（[実行例](../../examples/Http/Endpoint.lean)）。[H1 の復号](https://github.com/leanprover/lean4/blob/v4.37.1/src/Std/Http/Protocol/H1/Parser.lean#L351)で `0xff` を U+FFFD に置換すると元のバイトを復元できない。抽出前は `List UInt8` と出現順を保ち、索引にだけ `Std.TreeMap` を使う。
- [Mathlib の言語](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Computability/Language.lean)と [Weblib の橋渡し](../../examples/Mathlib/Language.lean)で受理する語の集合を表せる。`a/b; ;` に対する空白の二つの帰属や `a,b` の要素数を議論するには導出が要る。[型付き構文木](../../Spec/Http/MediaSyntax.lean)を表記に写し、任意長の入力には[専用の走査](../../Decide/HttpDecide/MediaType.lean)が同じ結果を返すことを示した。[Batteries の `List.isSome_mapM`](https://github.com/leanprover-community/batteries/blob/18769424d1fbdc9c879be31a1c59d2f3aa5622b1/Batteries/Data/List/Lemmas.lean) が扱う成功の有無に加え、パラメータが重複しても各値と順序を保存する必要がある。
- [CSLib の `SubsequentialTransducer.evalFrom`](https://github.com/leanprover/cslib/blob/96d264a41f1584f752bfc3f1542e13349eed8526/Cslib/Computability/Automata/DA/Transducer.lean) は末尾出力を持つ。[CRLF 分割](../../Decide/HttpDecide/CRLF.lean)ではチャンク末尾の CR を保留し、次が LF なら改行、そこで入力が終わればデータとする。SSE の単独 CR の規則とは異なる。ここでは `List.foldl_append` だけで分割不変性を導ける。この調査による Lake 依存の追加はない。
