# JSON の参照パーサー

[ドキュメント](../README.ja.md) · [仕様](README.ja.md) · [English](implementation.md)

このパーサーは入力を木に変換する。オブジェクトのキーが重複していても、値を上書きせず両方を残す。次の例では、その木を JSON Schema の判定に渡す。

[`JsonText.parse_exact`](../../Impl/JsonTextLean.lean) は、任意の文字列 `s` と木 `v` について `parse s = some v ↔ Text s v` を証明する。バイト列から読む `parseBytes_iff` は `Wire` との同値を示す。どちらも入力全体を扱う。

## JSON Schema と組み合わせる

リポジトリのルートで `lake build Weblib JsonTextLean JsonSchemaLean` を実行し、以下を `lake env lean --stdin` で試せる。

```lean
import JsonTextLean
import JsonSchemaLean
import JsonSchema.FromText
open JsonSchema

def checkText (s : Schema) (input : String) : Option Bool :=
  ((JsonText.parse input).bind fromTree).map (s.validate ·)

example (s : Schema) (input : String) :
    checkText s input = some true ↔ s.AcceptsText input :=
  (acceptsText_iff JsonText.parse_exact Schema.validate_conforms).symm

def name : Schema := .allOf [.assertion (.type .string), .assertion (.minLength 1)]
#eval checkText name "?"          -- none
#eval checkText name r#""""#      -- some false
#eval checkText name r#""京""#    -- some true
```

`none` は構文または解釈の段階で値が得られなかった場合。`some false` は値を得てから条件に合わなかった場合。[合成の定理](../../Spec/JsonSchema/FromText.lean)は、上のパーサーと判定器を同じ契約の別の関数に置き換えても使える。ここで与える `s` は既に正規化されたスキーマである。既存の `lake exe validate` は引き続き `Lean.Json.parse` を使う。

## 証明を読む

1. [字句](../../Impl/JsonTextLean/Lexer.lean)は仕様の `Token.next` を繰り返す。成功するたびに残りの文字数が減る。失敗したときに空白以外が残れば拒否する。
2. [構文](../../Impl/JsonTextLean/Parser.lean)はトークン数を再帰の上限に使う。[健全性と完全性](../../Impl/JsonTextLean/Correctness.lean)で、成功すれば文法の導出があり、導出があればその上限で足りることを示す。
3. [全体](../../Impl/JsonTextLean.lean)は値一つの後に未消費のトークンがないことを要求する。`parseBytes` は Lean の UTF-8 検査を通し、先頭の BOM は除去しない。

この実装は小さな入力と証明に向けている。処理系のスタックやメモリは有限であり、深い入れ子や長い文字列で使い切りうる。さらに `fromTree` は指数を展開するため、短い数値でも非常に大きな有理数になりうる。外部入力に使うには資源上限と中断の扱いが別途必要になる。

## 外部との照合

[JSONTestSuite の固定版](https://github.com/nst/JSONTestSuite/tree/1ef36fa01286573e846ac449e8683f8833c5b26a/test_parsing)を使う任意の検査。Linux で深い入れ子の事例に対応するため、検査プロセスのスタック上限を 256 MiB とした。

```sh
suite=$(mktemp -d)
rev=1ef36fa01286573e846ac449e8683f8833c5b26a
git -C "$suite" init -q
git -C "$suite" fetch --depth=1 https://github.com/nst/JSONTestSuite.git "$rev"
git -C "$suite" checkout -q FETCH_HEAD -- test_parsing
WEBLIB_JSON_SUITE="$suite/test_parsing" lake test -- JsonText
```

[検査コード](../../Interop/JsonText/Suite.lean)はバイト列を直接渡す。`y_` 95 件と `n_` 188 件がすべて一致。期待結果の指定がない `i_` 35 件は 21 件を受理し、14 件を拒否した。`WEBLIB_JSON_SUITE` が未指定なら `lake test` は実行ファイルのビルドまで行い、この照合を未実行と記録する。存在しないパスを指定すると検査は失敗する。
