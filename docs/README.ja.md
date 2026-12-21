# Weblib ガイド

[Weblib](../README.ja.md) · [English](README.md)

初めて Lean の証明を読むなら [2 月 29 日の例](standards/date.ja.md)から始めてください。文字列の書式と暦の条件をどう区別するかが分かります。

## JSON を読むところからアプリケーションまで

1. [JSON](json/README.ja.md) で同じキーが 2 回現れるとき、構文木には何が残るか
2. [JSON Schema](jsonschema/README.ja.md) で `city` を必須にするにはどの条件が必要か
3. [JSON-RPC](jsonrpc/README.ja.md) で `id` がない場合と `null` の場合に応答がどう変わるか
4. [挨拶サーバー](../examples/README.ja.md) で引数の検査結果を関数の型にどう反映するか

## 仕様と定理の索引

表のモジュール名を `import` に指定します。まとめて読むには [`import Weblib`](../Weblib.lean) を使います。

表では名前空間を一部省略しています。たとえば `JsonRpc` の `Compliant.silent` は次のように型を確認できます。

```lean
import JsonRpc

#check JsonRpc.Compliant.silent
```

| モジュール | 解説 | 定義 | 定理 |
| --- | --- | --- | --- |
| `FullDate` | [日付](standards/date.ja.md) | [`Represents`](../Spec/FullDate.lean) | [`Valid.shape`](../Spec/FullDate.lean) |
| `JsonText` | [JSON](json/README.ja.md) | [`Text`](../Spec/JsonText/Grammar.lean) | [`Text.unique`](../Spec/JsonText/Uniqueness.lean) |
| `JsonSchema` | [値の制約](jsonschema/README.ja.md) | [`Schema.Satisfies`](../Spec/JsonSchema/Schema.lean) | [`Value.equivalent_iff`](../Spec/JsonSchema/Invariance.lean) |
| `JsonSchema` | [文書の評価](jsonschema/document.ja.md) | [`Draft202012.Judgment`](../Spec/JsonSchema/Document.lean) | [`Judgment.unique`](../Spec/JsonSchema/Document.lean) |
| `JsonRpc` | [要求と応答](jsonrpc/README.ja.md) | [`Protocol.Exchange`](../Spec/JsonRpc/Server/Defs.lean) | [`Compliant.silent`](../Spec/JsonRpc/Server/Laws.lean) |
| `JsonPointer` | [値の選択](standards/porting.ja.md) | [`Selects`](../Spec/JsonPointer.lean) | [`Selects.unique`](../Spec/JsonPointer.lean) |
| `JsonPointer.Relative` | [相対ポインター](standards/formats.ja.md) | [`Syntax`](../Spec/JsonPointer/Relative.lean) | [`isPointer_iff`](../Spec/JsonPointer/Relative.lean) |
| `Uri` | [参照解決](standards/addresses.ja.md) | [`Resolves`](../Spec/Uri.lean) | [`resolve_iff`](../Spec/Uri.lean) |
| `Utf8` | [バイト列](standards/addresses.ja.md) | [`Valid`](../Spec/Utf8.lean) | [`validate_iff`](../Spec/Utf8.lean) |
| `Uuid` | [UUID の表記](standards/formats.ja.md) | [`Syntax`](../Spec/Uuid.lean) | [`isUuid_iff`](../Spec/Uuid.lean) |
| `Abnf.Codec` | [文法と構文解析](standards/abnf.ja.md) | [`Abnf.Derives`](../Spec/Abnf.lean) | [`Codec.parse_iff`](../Spec/Abnf/Codec/Basic.lean) |

## 参照実装を試す

| 解説 | import | 実装についての証明 |
| --- | --- | --- |
| [JSON のパーサー](json/implementation.ja.md) | `JsonTextLean` | [`parse_exact`](../Impl/JsonTextLean.lean) |
| [JSON Schema の判定器](jsonschema/implementation.ja.md) | `JsonSchemaLean` | [`validate_conforms`](../Impl/JsonSchemaLean/Correctness.lean) |
| [JSON-RPC の逐次サーバーと旧版からの移行](jsonrpc/implementation.ja.md) | `JsonRpcLean` | [`Server.compliant`](../Impl/JsonRpcLean/Conformance.lean) |

## リポジトリで検査する

最初の 2 つは Lean 4.37.1 だけで実行できます。Nix の設定は Linux 向けです。外部照合で使う実装とデータは [Interop](../Interop/README.ja.md) にまとめています。

| 目的 | コマンド |
| --- | --- |
| 仕様と定理を検査する | `lake test -- spec` |
| 参照実装と実例も検査する（任意の Mathlib 連携を除く） | `lake test -- proofs` |
| 仕様だけの開発環境に入る | `nix develop .#spec` |
| 外部照合の結果を表にする | `nix run .#coverage > coverage.md` |
| 仕様の単独ビルドから外部照合まで一通り検査する | `nix flake check` |

## 規格を追加する

- [設計とレビューの方針](principles.ja.md)で定理の前提と証明の範囲を確認する
- [規格間の依存関係](standards/README.ja.md)と[引用の調べ方](standards/references.ja.md)から原典の版を選ぶ
- [条文を Lean に移す](standards/porting.ja.md)手順に沿って [Std と Mathlib](standards/reuse.ja.md) から再利用できる型を探す

<details>
<summary>開発環境の Lean を更新するとき</summary>

[`lean-toolchain`](../lean-toolchain) と [`flake.nix`](../flake.nix) の `lean-nixpkgs` が同じ版の Lean を選ぶように変更します。`nix flake lock` を実行し、新しい開発環境で `lake clean` を一度実行してから検査します。

</details>
