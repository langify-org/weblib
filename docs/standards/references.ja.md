# 規格の引用をたどる

[ドキュメント](../README.ja.md) · [地図](README.ja.md) · [English](references.md) · [参照データ](references.json) · [生成と検索](../../tools/References.lean)

JSON Schema Core から UTF-8 の定義までの引用を、保存済みのデータでたどる。次のコマンドはリポジトリのルートで実行する。ネットワーク接続は不要だ。

```sh
bash tools/run-lean.sh tools/References.lean check
bash tools/run-lean.sh tools/References.lean core rfc3629
bash tools/run-lean.sh tools/References.lean rfc6901
```

最初のコマンドでデータを検査する。次のコマンドは最短経路の一つを表示する。

```text
core JSON Schema Core 2020-12 §15
norm → rfc6901 JavaScript Object Notation (JSON) Pointer
norm → rfc3629 UTF-8, a transformation format of ISO 10646
```

`norm` は規範参照を表す。最後のコマンドで中継点の RFC 6901 の参照先と更新情報が分かる。ほかに `rpc`、`validation`、`rfc8259` などを指定できる。

## 調査範囲

2026-12-21 取得。起点の版は [RFC 8259 §14](https://www.rfc-editor.org/rfc/rfc8259.html#section-14)、[Core §15](https://json-schema.org/draft/2020-12/json-schema-core#section-15)、[Validation §11](https://json-schema.org/draft/2020-12/json-schema-validation#section-11)、[JSON-RPC 2.0 §§1–2](https://www.jsonrpc.org/specification)。[Relative JSON Pointer](https://datatracker.ietf.org/doc/html/draft-handrews-relative-json-pointer-01#section-11) は引用された草案 -01 に固定した。

| 関係 | 取得方法と探索の境界 |
| --- | --- |
| `norm` | 規範参照 654 本。二つの Schema 文書と草案の参照表を転記し、RFC では [IETF Datatracker](https://datatracker.ietf.org/api/v1/doc/relateddocument/?source__name=rfc8259) の `refnorm` を再帰的にたどる。RFC 8259 の ECMA-404、IEEE 754、Unicode は手で補った |
| `cites` | RPC が明示する RFC 4627 と 2119 の 2 本。RPC は参照表を規範と参考に分けていない |
| `series` | [RFC Index](https://www.rfc-editor.org/rfc-index.xml) による取得時点の STD・BCP の構成 51 本。原文がすべての構成文書を引用したという意味にはならない |
| `info`、`updated-by`、`obsoleted-by` | 参考文献、更新、廃止は記録だけ。自動ではたどらない |

最初の 3 種類を新しい参照先がなくなるまでたどった結果は **222 項目（うち RFC 185 件）と 707 本の関係** だった。循環や重複する別名を含む。たとえば RFC 6530 と RFC 6531 は互いを参照する。参照関係をそのまま Lean の import に写すと循環してしまう。

RFC 以外の規格は上記の手で確認した範囲で止めた。古い RFC の一括した参考文献が `refinfo` に分類される場合や、条文が暗黙に必要とする概念もある。たとえば RFC 3339 §5.6 の ABNF は参考側にある。経路がなくても意味上の依存はありうる。反対に、出版手続きまでたどれることは、その形式化が日付の判定に必要だという意味ではない。

## 更新する

更新時は `nix develop` に含まれる curl と XMLStarlet を使う。検索と検査は Lean だけで実行できる。

`bash tools/run-lean.sh tools/References.lean update` だけがネットワークを使う。起点の版や参照表を変更するときは [`roots.json`](../../tools/roots.json) も原文と照合する。更新後は差分を確認し、上の集計と取得日を改訂する。データの変更だけで既存の Lean 定義の版を変更しない。
