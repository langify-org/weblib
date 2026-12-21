# Weblib の設計思想

[Weblib](../README.ja.md) · [English](principles.md)

**人が確かめたいのは、何を正しいと決めたか。** たとえば通知を受け取ったサーバーは、応答を送らずに状態を変えてよい。この約束がどこに書かれていて、実際のサーバーがなぜ守れるのかを、規格を知る人が自分で追えるようにする。

## 一度組み立てたものを、次の層の一つの概念にする

数学的な構造を豊かにするほど、使う人が考えることは減るだろうか。たとえばプロフィールを一度検査した後で、住所から都市名を取り出したい。[この例](jsonschema/README.ja.md)では、プロフィールから住所を読み出すと検査済みの住所が手に入る。住所から都市名を取り出すときにも同じ操作を使う。階層が増えても、キーの存在や型を確かめる証明は一度書けば済む。

原理を少なくすることと、人が覚えることを少なくすることは、ときに違う方向を向く。ライブラリの価値は、すでに示した事実を次の人が自然な名前で見つけ、必要な分だけ使えるところにある。公開する型と法則がその入口になる。

## 何を Weblib に入れるか

Web 上の異なるシステムが合意する必要のあることを、再利用できる単位で定式化する。出発点は公開された規格の特定の版と、それを使う具体例。規格ごとに実装できた範囲を明記し、複数の規格を組み合わせても個別の定義が読めるようにする。

[挨拶の例](../examples/Greeting.lean)で考えよう。

| 問い | 答えを持つ場所 |
| --- | --- |
| ID がないときに応答するか | [JSON-RPC](../JsonRpc/Request.lean) |
| 名前が空の文字列なら条件を満たすか | [JSON Schema](../JsonSchema/Assertion.lean) と `Greeting.input` |
| 検査に失敗したらどのエラーにするか | `Greeting.handle` が JSON-RPC の `invalidParams` を選ぶ |
| 誰にどんな挨拶をするか | `Greeting.greet` |

同じ分担を MCP にも試したい。ツール呼び出しがどの入力スキーマに従うかは MCP、呼び出しをどの上流に送るかは Gateway の方針に置く。新しい規格を足す動機は、別の実装者とも共有できる約束が見えたときに生まれる。

## 規格の言葉を、性質に合う型で書く

原文の用語と節番号から Lean の宣言へ進めるようにする。記述の形は、何を区別する必要があるかで決める。

- 一緒にあるものは構造体にする。[`Call`](../JsonRpc/Request.lean) はメソッドと引数をまとめる。
- 場合によって持つものが変わるときは帰納型にする。[JSON-RPC §4.1](https://www.jsonrpc.org/specification#notification) の通知は要求の一種。`Request.notification` と `Request.withId .null` を区別できる。
- 値に対する条件は述語にする。[`Schema.Satisfies`](../JsonSchema/Schema.lean) はスキーマと値を受け取る。後の処理が証拠を使う場所でだけ、値と証明を `s.Valid` にまとめる。
- 複数の答えを許す仕様は関係にする。[`Protocol.Exchange`](../JsonRpc/Server/Defs.lean) はどの入力にどの応答を返してよいかを定める。

## 規格に残された自由を保つ

[JSON-RPC §6](https://www.jsonrpc.org/specification#batch) はバッチの応答順を選べる。同じ ID が二つあれば二つの応答が要る。集合にすると重複が消え、リストの等式を要求すると実行順まで固定される。そこで [`Protocol.Batch.ids`](../JsonRpc/Batch/Permutation.lean) は順列で書く。順番に処理する参照サーバーには、より強い [`Semantics.Batch.ids`](../implementations/JsonRpcLean/Server/Laws.lean) が成り立つ。[適合性の証明](../implementations/JsonRpcLean/Conformance.lean)でこの二つを結ぶ。

JSON Schema では、ある値が条件を満たすかどうかに答えは一つだけある。したがって [`validate_iff`](../implementations/JsonSchemaLean/Correctness.lean) は双方向の同値になる。仕様によって正しさを表す定理の形も変わる。

## どこまで読めばよいか

1. **約束を読む。** 対象の版、対応する条文、Lean の型と定義を見比べる。述語の名前だけでは仮定は分からない。たとえば `Server.compliant` のメソッド契約はハンドラ自身から得ている。[Ping](../examples/JsonRpc/Ping.lean) は期待する答えを先に指定する。
2. **定理を読む。** 量化された入力、前提、結論に注目する。実行例が呼ぶ関数と定理が扱う関数を照合する。実装を高速化するときも約束は残し、新しい関数に対して同じ性質を示す。
3. **外との境界を読む。** [JSON-RPC の出力](jsonrpc/implementation.ja.md)や [JSON Schema の変換](jsonschema/README.ja.md)で証明が届く場所を確認する。成功、入力の不適合、未対応、資源上の制限を区別する。

Lean のカーネルと、[主要な定理の公理検査](../tests/Proofs.lean)が許す `propext`、`Classical.choice`、`Quot.sound` が証明を信頼する前提になる。原文と定義の対応は人がレビューする。ネイティブ実行ではさらに Lean のコンパイラ、ランタイム、外部の入出力を信頼する。[JSON-RPC の差分検査](../tests/jsonrpc/interop.py)と[公式のスキーマ事例](../tests/jsonschema/suite.py)で、外から観測した振る舞いも照合する。

## 一つのライブラリを小さく保つ

仕様だけを学ぶ人がサーバーの起動方法を知る必要はない。`Weblib` は各仕様を集め、`JsonRpcLean` と `JsonSchemaLean` はそれぞれ自分の仕様に依存する。二つが出会うのは実例の中だ。[共有している補題](../implementations/JsonData/Recursion.lean)は、JSON オブジェクトを再帰的にたどるときに部分が小さくなるという一つの事実だけ。

ディレクトリはその依存関係に合わせる。新しい抽象化や外部依存を増やすときは、どの定義が読みやすくなり、どの証明を再利用でき、どの前提が増えるかを具体例で確かめる。小さな利用例から条文、型、定理、実行結果までたどれることを、次の規格を加える目安にする。
