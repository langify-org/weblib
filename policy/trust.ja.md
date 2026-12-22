# 依存・還元・信頼性の方針

[規約一覧](README.ja.md) · [English](trust.md) · [再利用の棚卸し](../docs/records/reuse.ja.md) · [還元候補](../docs/records/upstream.ja.md) · [審査済みパッケージ](lean.json)

Weblib は Lean の既存の定義や定理を使って Web 標準を形式化します。規格を越えて使える成果は適切なプロジェクトへ提案します。**Spec でも Mathlib や CSLib を採用できます。** 採用の単位はリポジトリ、コミット、用途、直接 import するモジュールです。

## 依存先を選ぶ

1. **意味を照合する。** 条文が区別する入力を二つ選び、候補の型や関数でも区別できるか確認します。たとえば URI のポートの文法は `65536` を許すので、この段階で `UInt16` に変換すると情報が失われます。[型の選び方](../docs/standards/reuse.ja.md)も参照してください。
2. **既存の成果を探す。** [再利用の棚卸し](../docs/records/reuse.ja.md)を読み、候補の仮定を比較します。Weblib 内と Lean 同梱の Init・Std・Lean から調べ、Mathlib、CSLib、Batteries などの該当モジュールと比較します。意味が一致すれば再利用し、表現だけが異なる場合は変換と対応定理を検討します。独自定義を残すときは、差が出る例や追加コストを記録します。
3. **供給元と費用を調べる。** `leanprover` と `leanprover-community` は優先調査先です。どの組織でも管理者、保守状況、対象 Lean 版、ライセンス、導入コード、推移依存、ビルド時間、利用者への影響を確認します。その他の組織では選定理由と撤退方法も明記します。保守や権利関係が不明なら採用を保留します。
4. **必要な範囲に限定する。** 利用する最小のモジュールを選びます。テストやドキュメント専用の依存は通常の利用者から分離します。接続だけが目的なら[別環境での Mathlib の例](../examples/Mathlib/Language.lean)も選択肢です。

## 4 層の境界を保つ

| 層 | 役割 | 許可する依存先 |
| --- | --- | --- |
| `Spec/` と `Weblib.lean` | 実装に依存しない定義、契約、定理 | Spec、同梱の `Init`・`Std`・`Lean`、直接 import を審査した `spec` 欄のモジュール |
| `Impl/` | 参照実装と Spec に対する適合性証明 | Spec、Impl、同梱モジュール、直接 import を審査した `impl` 欄のモジュール |
| `examples/` | 公開 API の使用例、固定の境界事例、アプリケーション | 関連ライブラリと審査済みの依存先 |
| `Interop/` | 外部照合と再現 | 実例を含む検査対象のライブラリや実行ファイル、審査済みの比較相手とデータ |

Spec は Impl、実例、Interop を取り除いても検査できるようにします。規格が定める処理の実行可能な定義は Spec に置けます。Impl から比較用コードを参照しません。再エクスポートでもこの境界を保ちます。開発ツールは検査対象の層と審査済みの依存先を使えます。外部の実行系やデータは [Nix](../flake.nix) で固定し、[外部照合の規約](interop.ja.md)に従います。

## Lake パッケージを追加・更新・削除する

現行のビルドは GitHub 上のリポジトリ直下にある Lake パッケージと標準のビルドディレクトリに対応しています。ほかの配置が必要なら、検査と Nix の取得方法を合わせて拡張します。

1. 取得元とビルド時に実行されるコードを確認します。ルートの [lakefile.toml](../lakefile.toml) に `[[require]]` を追加し、`name`、HTTPS の `git`、40 桁のコミット `rev` を指定します。リポジトリのルートで `lake --keep-toolchain update <名前>` を実行し、[ロックファイル](../lake-manifest.json)の差分全体を確認します。
2. [lean.json](lean.json) に直接・推移依存を各 1 件登録します。ロック上で `«test-dep»` と表記されても、登録名はディレクトリ名の `test-dep` にします。各 `rev` は解決済みコミットです。上流の入力がタグやブランチでも推移依存の解決結果を固定します。展開後のソースのハッシュは下記で取得し、審査した版と照合します。
3. `spec` と `impl` は各層が直接 import する完全なモジュール名です。推移依存は両方を空にします。直接使うならルートの依存に昇格します。更新時は仮定、公開 API、推移依存とライセンスの差分も再審査し、削除時は不要になった許可・登録を取り除きます。
4. 設定、ロック、審査記録を一緒に更新します。ビルド前に `python3 tools/policy/check.py` を実行し、続いて下記の残りの検査を実行します。PR で Weblib のレビュアーに出所・許可範囲・導入効果の判断を依頼します。記録を追加しただけでは供給元の信頼性は確認できません。元に戻す場合はコード、設定、ロック、審査記録を一緒に戻します。

```sh
nix store prefetch-file --unpack --json "https://github.com/$repo/archive/$rev.tar.gz"
```

次は[一時環境で試した例](../docs/records/reuse.ja.md)です。実際の採用状況は [lean.json](lean.json) を参照してください。

```json
[
  {
    "name": "batteries",
    "repo": "leanprover-community/batteries",
    "rev": "18769424d1fbdc9c879be31a1c59d2f3aa5622b1",
    "hash": "sha256-RcvfaoaxNUn7035cHFZoydut+fl83Lu8GOi8XIpcieY=",
    "license": "Apache-2.0",
    "reason": "Use List.isSome_mapM in JsonText.Model.defined",
    "spec": [
      "Batteries.Data.List.Lemmas"
    ],
    "impl": []
  }
]
```

## 原典と第三者の権利

[Apache-2.0](../LICENSE) は Weblib 独自の成果に適用します。規格を読んで独自に記述した定義と、原典の文法・表・例を取り込んだ箇所を区別します。発行元、文書の版、対象部分の条件を確認し、必要な表示をソースや配布物に残します。出所や許諾範囲が不明な箇所の転載は保留します。

たとえば [ABNF 定義](https://trustee.ietf.org/documents/trust-legal-provisions/code-components-list-3/)は IETF のコードに該当します。[発行時期と条件](https://www.ietf-ipm.org/faq/)を確認し、[RFC 5234](../docs/progress/rfc5234.md) と [RFC 6901](../docs/progress/rfc6901.md) のように個別に記録します。規格本文や別団体の文書はそれぞれの条件を確認します。

各文書の[棚卸し](coverage.ja.md#文書の追加と改訂)の `rights` 欄に条件と用途を記録し、[第三者の権利表示](../THIRD_PARTY_NOTICES.md)を更新します。[テスト集の取得元や版](../THIRD_PARTY_NOTICES.md#external-test-data)を変えるときもライセンスを再確認します。Weblib の再配布時はライセンスと該当する表示を同梱します。

## 汎用的な成果を還元する

- 数学的な結果は [Mathlib](https://leanprover-community.github.io/contribute/index.html)、形式言語や計算機科学の理論は [CSLib](https://github.com/leanprover/cslib/blob/main/CONTRIBUTING.md)、汎用データ構造の補題は [Lean・Std](https://github.com/leanprover/lean4) や [Batteries](https://github.com/leanprover-community/batteries)、テスト生成・縮小は [Plausible](https://github.com/leanprover-community/plausible) を検討します。規格の版、解釈、適合性や相互運用の判断は Weblib に残します。
- 再利用できる結果を証明したら、上流の現行版と進行中の提案を調べます。同等の成果が既にあれば[再利用の棚卸し](../docs/records/reuse.ja.md)に記録します。新しい候補には安定した ID を付けます。[候補一覧](../docs/records/upstream.ja.md)に利用箇所、一般化した主張、提案先、既存成果との差、次の確認を記録します。汎用部分から RFC 固有の型を外し、最小の import と利用例で証明を試します。
- 公開前に出所、[Weblib のライセンス](../LICENSE)、[第三者の権利表示](../THIRD_PARTY_NOTICES.md)、提案先の貢献手順を確認し、各成果を相手の条件で投稿できる権限があるか確かめます。Agent は明示的な依頼を受けてから外部に投稿します。上流の返答を待つ間も Weblib の作業を続けられます。
- 提案後は URL と判断を追記し、Weblib で採用した版も記録します。採用されたら対応リリースで上記の依存審査を行い、利用箇所を移行してから重複を除きます。見送り時は理由と再検討条件を残します。

## 信頼性と検査

```sh
python3 tools/policy/check.py
lake test -- spec
lake test -- proofs
nix flake check -L --no-update-lock-file
```

- [依存検査](../tools/policy/check.py)は Python 3.11 以上で動き、ネットワークを使わず設定・ロック・審査記録の対応を調べます。手元で Lake の参照先を上書きしていない作業コピーで実行します。Nix はハッシュを指定してソースを取得し、ビルド内だけで Lake の参照先をそのコピーに切り替えます。取得名にはリポジトリとコミット全桁を含め、版を更新したときに古いハッシュのまま以前のストアパスが再利用されるのを防ぎます。CI の Action もコミットで固定し、ツールとデータの変更はレビューします。
- [Lean 監査](../tools/WeblibAudit.lean)は監査対象の全ローカルモジュールと監査用モジュールが、`.lake/build/lib/lean` 内の所定の `.olean` に解決されることを確認します。Spec と Impl の直接 import は出所、層別の許可、未使用の許可を検査します。検索パスの照合では既存のビルド成果物の内容まで保証できないため、CI ではクリーンビルドを使います。監査対象の各宣言が外部の定理を経由して使う公理も調べます。許可するのは `propext`、`Classical.choice`、`Quot.sound` のみです。`sorry` や新しい公理は導入しません。未検証の仮定をテスト結果として扱うことも禁止します。
- `spec` は Spec と Weblib、`proofs` はさらに Impl と Greeting を公理監査します。ほかの実例はコンパイル検査で、別環境の Mathlib 例は[個別に検査](../docs/standards/reuse.ja.md)します。未使用の外部宣言すべて、外部プロセス、ビルドスクリプトは公理監査の対象外です。
- 人が条文と定義の対応、定理の仮定、コードの出所、実行経路を確認します。外部コードを取り込む場合は版、元ファイル、ライセンス、必要な表示、変更点を残します。差分 PBT の結果には比較相手・入力範囲・未検証部分を添えます。[カバレッジの規則](coverage.ja.md)に沿って証明と観測を別々に報告します。
