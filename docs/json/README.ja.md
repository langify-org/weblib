# JSON · RFC 8259

[Weblib](../../README.ja.md) · [English](README.md) · [設計思想](../principles.ja.md)

**設計案。** Weblib に独立した RFC 8259 の形式仕様はまだない。この章は、何を定義すれば [JSON-RPC](../jsonrpc/README.ja.md) と [JSON Schema](../jsonschema/README.ja.md) が共通の土台を持てるかを整理する。

## 名前が二度現れたら

```json
{"city":"京都","city":"奈良"}
```

[§4](https://www.rfc-editor.org/rfc/rfc8259.html#section-4) の文法ではこの形を書ける。名前の一意性は推奨されている。受信側は重複を理由に拒否することも、最後の値を残すこともあると原文にある。一方で [§9](https://www.rfc-editor.org/rfc/rfc8259.html#section-9) は文法に従うテキストの受理を求める。重複を拒否する設計では、その条件がどの段階で加わるかを明示したい。[I-JSON §2.3](https://www.rfc-editor.org/rfc/rfc7493.html#section-2.3) には重複を禁止する規則がある。

最初からオブジェクトをキーが一意な辞書にすると、二度現れたことを後から調べられない。そこで次の問いを別々に扱う。

| 読む条文 | 仕様に書きたいこと | 確かめたい性質 |
| --- | --- | --- |
| [§§2–7](https://www.rfc-editor.org/rfc/rfc8259.html#section-2) | 文法と各生成規則が表す内容 | 内容を持つ入力と文法で許される入力が一致する |
| [§8](https://www.rfc-editor.org/rfc/rfc8259.html#section-8) | UTF-8 のバイト列、エスケープ、単独サロゲートの扱い | 同じ文字を直接書いた場合とエスケープした場合に同じ名前として扱える |
| [§§4, 6](https://www.rfc-editor.org/rfc/rfc8259.html#section-4) | 重複した名前や数値の精度に関する選択 | 解釈の方針を決めたとき、値がどこまで一意に決まるか |
| [§§9–10](https://www.rfc-editor.org/rfc/rfc8259.html#section-9) | パーサーと生成器の契約、宣言した上限 | 受理・拒否の条件と、値を出力して再度読むときの保存条件 |

## 現在の二つの出発点

- [`JsonRpc.Spec.request`](../../JsonRpc/Request.lean) は `Lean.Json` のフィールドを見る。ID の省略と明示的な `null` は区別できる。元の文字列がどう読み取られたかはこの述語の外にある。
- [`JsonSchema.Value`](../../JsonSchema/Value.lean) は数を `Rat` で持ち、[等しさ](../../JsonSchema/Equality.lean)ではオブジェクトのキー順を捨てる。`1/3` のように有限の JSON 数値で書けない有理数や、キーが重複したリストも Lean 上では構成できる。

したがって「すべての値が JSON 文書から得られる」という主張には、値の範囲を定める仮定が要る。

## 最初の到達点

まず文法上の内容、方針を適用した値、スキーマによる合否を分ける。具体的には `{"city":}`、上の重複例、`{"city":""}` の三つを、それぞれ構文エラー、重複禁止方針による拒否、一文字以上を要求するスキーマへの不適合として説明できること。その上で、同じ値を表す二つの入力に対してスキーマの合否が変わらない条件を証明したい。

[faenuccio/lean_json_verif の条文対応表](https://github.com/faenuccio/lean_json_verif/blob/b349185dcb35f2e038c7ef6e9539cec9d0be047e/json_spec/RFC8259-COVERAGE.md)は、原文と著者の解釈を照合する参考になる。[scidonia/jsonspec](https://github.com/scidonia/jsonspec/tree/2215d2120ef8cca18ecfc0ca6ad213f0c0eb6380) は入力の位置と資源上限を扱う別の定式化。どちらも外部の先行研究で、現時点の Weblib に依存として加えていない。
