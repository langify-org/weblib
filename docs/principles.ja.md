# Weblib の設計思想

[Weblib](../README.ja.md) · [English](principles.md)

**一つの規格を読んだ人が、何を正しいと決めたのかを自分で確かめられるようにする。**

たとえば「サーバーは通知に応答してはならない」と聞いたとき、気になるのは、何が通知なのか、バッチの中ではどうなるのか、処理自体は行ってよいのか、ということだ。Weblib はそうした問いに、原典と照合できる短い定義と、何度でも利用できる定理で答える。

## 形式仕様だけで成立する

Weblib の成果物は、公開された規格の特定の版について書いた **定義と定理** である。規格を形式化した範囲と、参照実装が動く範囲は別々に記録する。実装のない章にも、規則どうしの関係を調べたり、別のライブラリの正しさを述べたりする用途がある。

たとえば [JSON Schema の値の等しさ](../JsonSchema/Invariance.lean)は、どの正規化済みスキーマでも二つの値を区別できないことと同値になる。利用者はこの結果を自分の証明に持ち込める。検証器の実行手順を知る必要はない。

人が書いた実装にも、AI が生成した実装にも、同じ公開された契約を使う。実装を変更したら、その契約を新しい関数が満たすことを示す。契約自体を変える変更には、どの入力で何が変わるかを示す具体例と、根拠となる条文を添えたい。

## 原典から定義を選ぶ

[地図](standards/README.ja.md)で規格が共有する定義を探し、[移植ガイド](standards/porting.ja.md)で一つの条文から証明まで進める。

**原文で区別しているものを区別する。** [JSON-RPC §4.1](https://www.jsonrpc.org/specification#notification) の Notification は Request の一種だ。[二つのコンストラクタ](../JsonRpc/Request.lean)は、ID の省略と明示的な `null` を別の値にする。

**規格の自由を残す。** [§6](https://www.jsonrpc.org/specification#batch) ではバッチの応答順を選べる。同じ ID の要求が二つあれば応答も二つ要る。集合では重複が消え、リストの等式では順番まで決まる。[`Protocol.Batch`](../JsonRpc/Batch/Defs.lean) は対応する応答列の順列を許す。順番に処理する実装が示すリストの等式は、その実装の性質として残す。

**規範の強さを保つ。** [RFC 8259 §4](https://www.rfc-editor.org/rfc/rfc8259.html#section-4) の名前の一意性は推奨で、[I-JSON §2.3](https://www.rfc-editor.org/rfc/rfc7493.html#section-2.3) では必須になる。文法、版やプロファイルによる追加条件、運用上の選択を区別する。[JSON の章](json/README.ja.md)でこの違いを扱う。

## 定理から仕様を点検する

型を選ぶときは、読者が何を確かめられるかを考える。

| 問い | 何を示すか | Weblib での例 |
| --- | --- | --- |
| 条件を満たすものはあるか | 具体的な証人を構成する | [Ping](../examples/JsonRpc/Ping.lean) が独立に定めた契約を満たす |
| 答えは一つに決まるか | 同じ入力に対する二つの解釈を比較する | [`Spec.request_unique`](../JsonRpc/Request.lean) |
| どの違いが観測できるか | 観測できない変更と、区別できる反例を示す | [`Value.equivalent_iff`](../JsonSchema/Invariance.lean) |
| どの選択を変えてよいか | 許される変更の下で性質が保たれることを示す | [`Batch.permute`](../JsonRpc/Batch/Permutation.lean) |
| 別の判定器に置き換えられるか | 受理と拒否の両方向を調べる | [`Conforms.agree`](../JsonSchema/Conformance.lean) |

「成功したら正しい」だけなら、すべて拒否する実装も条件を満たしうる。同様に、二つの適合実装が一致するという定理だけでは、適合実装が存在するかどうかは分からない。[`validate_conforms`](../implementations/JsonSchemaLean/Correctness.lean) は正規化済みスキーマについてその証人を与える。

## 一度示した事実を、次の層で使う

[プロフィールから都市名を読む例](jsonschema/README.ja.md)では、検査済みのプロフィールから住所を取り出すと、住所自身もそのスキーマの証明を持っている。都市名を取り出すときにも同じ操作を使える。構造が何層になっても、フィールドの存在を示す証明を毎回書かずに済む。

リポジトリもこの依存関係に沿っている。

- [`JsonText.Model`](../JsonText/Model.lean) で名前と文字列の扱いを定め、[Schema](../JsonSchema/FromText.lean) と [RPC](../JsonRpc/FromText.lean) はそれぞれ数とオブジェクトの表現を選ぶ。`same_domain` は、どちらの表現でも値が得られるテキストの範囲が同じだと保証する。
- [`implementations/`](../implementations/) は各章を利用する任意の実装とその適合性証明を置く。具体的なデータ構造に必要な[再帰の補題](../implementations/JsonData/Recursion.lean)もここに置く。
- [`examples/`](../examples/README.ja.md) で規格を組み合わせる。リクエストの ID を保つことは JSON-RPC の責務、空の名前を拒否することは挨拶メソッドの選択だ。

## レビューの順序

1. **原典と解釈**　版、節、規範語、対象となる値の範囲を確認する。判断が分かれる入力と、選択の理由をガイドに残す。先行研究を使う場合は、借りた定義、Weblib で証明したこと、まだ確かめていない対応を区別する。
2. **公開された型と定義**　入力を狭めすぎていないか、ある実装だけの都合が入り込んでいないかを調べる。型名の背後の述語まで読む。
3. **定理の前提と結論**　全入力に対する保証か、成功時の保証かを確かめる。Lean カーネルが証明を検査する。[主要定理の公理検査](../tests/Proofs.lean)で許すのは `propext`、`Classical.choice`、`Quot.sound`。
4. **実行との接点**　定理に登場する関数と実際に呼ぶ関数を照合する。未証明の変換、コンパイラ、ランタイム、外部 I/O を明記する。[差分検査](../tests/jsonrpc/interop.py)と[規格の事例](../tests/jsonschema/suite.py)は、外部との食い違いを見つける手段になる。

この順序で読めるなら、新しい章は一つの定義と小さな定理から始められる。
