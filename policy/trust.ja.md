# アーキテクチャ・依存審査・信頼境界

[規範ポリシー体系](README.ja.md) · [English](trust.md) · [Lean 4 規約](lean-style.ja.md) · [再利用の棚卸し](../docs/records/reuse.ja.md) · [還元候補](../docs/records/upstream.ja.md) · [審査済みパッケージ](lean.json)

Weblib は形式仕様を読みやすく単独で監査可能な状態に保ちながら、既存の Lean の定義や定理を活用して Web 標準を形式化します。「`Spec` より強い片方向の参照実装」を挟むことで緩すぎる `Spec` が外部照合を素通りしてしまう問題を避けるため、Weblib は純粋な仕様（`Spec/`）と、カーネルで双方向同値（`↔`）を検査された決定手続き（`Decide/`）、外部実装との差分照合（`Interop/`）、および具体的な利用例（`examples/`）を分離しています。**`Spec` でも Mathlib や CSLib などの審査済みライブラリを採用できます。** 審査の単位はリポジトリ、40 桁コミット、導入目的、および Weblib が直接 import するモジュール名です。

## レイヤー境界と公理の規約

| レイヤー | 直接 import できるもの | 認識論上の役割 |
| --- | --- | --- |
| `Spec/` と [`Weblib.lean`](../Weblib.lean) | `Spec`、Lean 同梱の `Init`・`Std`・`Lean`、および [`lean.json`](lean.json) の `spec` 欄で審査された外部モジュール | 純粋なプロトコルデータ型、宣言的な `Prop` 関係と定理（および規格自身が定める構文コーデック） |
| `Decide/` と [`WeblibDecide.lean`](../WeblibDecide.lean) | `Spec`、`Decide`、Lean 同梱モジュール、および [`lean.json`](lean.json) の `decide` 欄で審査された外部モジュール | `#eval` と `Interop` のための実行可能な決定手続き（カーネル検査済みの `↔` 定理で `Spec` と直結） |
| `examples/`・`tools/` | 必要な層と審査済みの依存。リポジトリの検査と進捗管理は Lean で実装 | 1 つのプロファイルを選んだ応用サンプル（`Spec` への適合例）および監査・進捗検証ツール |
| `Interop/` | 各スイートで外部実行系とテストデータを `Interop/<Subject>/peer.nix` に固定し、[`Interop/`](../Interop/README.ja.md) に用途と再現手順を記載 | 独立した外部実装および公開テスト集との差分照合 |

- **`[論理的保証]` 厳格な層分離。** `Spec` は作業ツリーから `Decide`・`examples`・`Interop` を完全に取り除いた状態でも、単独でビルド・公理監査を通過しなければなりません（`nix flake check` の `checks.spec` で機械検査）。`Decide` から比較用ハーネスや実例・テストツールを参照してはならず、また `examples/` の宣言はカバレッジ用の `WEBLIB_EVIDENCE` インデックスから除外されます。この境界を迂回するための再エクスポートも禁止します。
- **`[論理的保証]` `sorry` と未承認公理の禁止。** 監査対象の宣言は `sorry`（`sorryAx`）や独自公理に依存してはなりません。プロジェクト内外の定理を推移的にたどって許可される公理は `propext`、`Classical.choice`、`Quot.sound` の 3 つのみです。未証明の仮定をテストや `Bool` 判定に紛れ込ませてはなりません。
- **`[論理的保証]` `Decide` に対するカーネル `↔` 同値検査。** インベントリの `decisions` に登録される各エントリ `(function, spec, iff)` は、[`WeblibAudit.lean`](../tools/WeblibAudit.lean) と [`Evidence.lean`](../tools/Progress/Evidence.lean) によって Lean カーネルの型構文木（`Expr`）上で検査されます。`iff` は空虚な `False` や未参照の `Prop` 仮定を含まない `LHS ↔ RHS` を結論とし、片辺に `function`（`spec` 非含有）、もう片辺に `Decide/` の定数を一切含まない純粋な `Spec/` 定数のみによる `spec` を分離していなければなりません。`Prop` 引数がない場合（`Unconditional`）、パラメータ型の全入力にわたって `function` と `spec` の外延は完全に一致します。`Abnf.Covered g name n` のような依存証明引数がある場合は、`docs/progress/<id>.md` の `Domain condition` 欄にそのまま開示されます。片方向の包含定理（`function x = y → spec x y`）は `decisions` で拒否されます（1 つの裁量を選んだ応用実装は `examples/` に配置します）。
- **`[構造整理則]` `Spec/` の可読性維持と `Decide/` の最小化。** `Spec/` と `Decide/` を分けるのは、`Spec/` を読む人が走査ループや停止性燃料に煩わされずに条文の論理構造を読めるようにしつつ、利用者が `WeblibDecide`（または `<Subject>Decide`）を import して `#eval` を使えるようにするための構造整理則です。独立した実装カバレッジ（`Impl %`）という指標は存在しないため、`Decide/` に `TreeMap` キャッシュや二重実装のような実行時最適化を持ち込まず、明快な決定手続きのみを置いてください。
- **`[構造整理則]` 共有仕様変更時の影響確認と状態プロトコルの前提明示。** ほかの文書から参照される仕様や要件の意味を変更するときは（要件 ID や分母が変わらない場合でも）、`lake exe progress dependents <id>` を実行して `uses` と `sourceRefs` を経由する利用側を特定し、実際の Lean import と各公開 API で差が出るケースを確認します（複数の版を扱う場合は同じ入力を両方の版で検証）。状態遷移を伴うプロトコルのモデルでは、主体（アクター）、初期状態、許可される遷移、および外部から観測可能な履歴を明示し、逐次状態の証明を並行制御の根拠なしに並行実行の保証として提示してはなりません。時刻、通信路、乱数、暗号プリミティブ、脅威モデルの仮定は定理の型または docstring に明記し、形式証明とテスト観測は常に分けて報告します。

## 残存する 5 つの穴（機械検査が閉じない監査境界）

すべての `[論理的保証]` を通過し `[構造整理則]` に従っていても、誤りの余地は小さくなるだけで**ゼロにはなりません**。作成者・レビュアー・AI エージェントは、機械検査の外側に残る次の 5 つの穴を直接監査しなければなりません。

1. **`[残存する穴]` ハーネス・比較射影の情報落ち（`Decide/` → `Interop/<Subject>/*.lean` / `compare.mjs`）。** カーネルによる `↔` 保証は Lean の `Decide` 層までです。`Interop/<Subject>/*.lean` の JSON 変換や比較スクリプトが結果の一部フィールドしか比較していなかったり、入力を事前フィルタしたり、両辺に情報を潰す正規化（`norm(weblib) == norm(peer)`）をかけていた場合、捨てられた情報に関する `Spec` の誤りは素通りします。
2. **`[残存する穴]` 原典条文と `spec` 契約の粒度ズレ。** 原典の 1 要件が条件 A・B・C を課しているのに、`decisions` と `pbt` に接続された `Spec` 述語が A だけを検査しており、B・C が弱い（あるいはインベントリから抜けている）場合、機械検査は A の `↔` だけで通過します。
3. **`[残存する穴]` 生成器の死角（有限サンプリング）。** `Spec` と `Decide` は `↔` で結ばれているため、両者が同じ境界ケース（`NUL` バイト、非 ASCII の `obs-text`、末尾の空スロット、暦の境界など）を同じように読み違えており、かつ差分 PBT の生成器がその境界入力を一度も生成しなければ、外部実装との不一致は発火しません。
4. **`[残存する穴]` 非決定・裁量仕様における過大近似（緩すぎ）。** 出力が一意な関数型の決定手続き（`eval x = y ↔ C x y`）では、`eval x == peer x` によって `peer x` の受理とそれ以外の全出力 `y' ≠ peer x` の拒否が同時に検証されます。一方、規格が複数の出力を許す箇所（`MAY`、バッチ応答の任意順列、未規定のエラー回復など）で `check x (peer x) == true` のみを検査すると、正例の `Peer` 出力だけでは `Peer ⊆ Spec`（「`Spec` が厳しすぎないか」）しか測れず、**`Spec` が緩すぎないか（極論 `Spec x y := True` でも通ってしまう穴）を検出できません**。裁量のある条文は、一意に定まる不変量射影（応答 ID の多重集合など）の関数一致で検証するか、`Spec/` 側の否定定理・一意性定理で境界を縛ってください。
5. **`[残存する穴]` 観測不能な条文と単一 Peer との共通誤読。** 外部ライブラリの API 入出力に現れない抽象要件は正当に `Interop` 非計上（`Interop < 100%`）となり、また比較相手が 1 実装しかない場合はその実装と共通の誤読をしていても一致してしまいます。固定した原典本文との条文単位の照合は不可欠です。

## 依存先を選ぶ

1. **意味を照合する。** 条文が区別する入力を二つ選び、候補の型や関数でもその違いを保持できるか確認します。たとえば URI のポート文法は `65536` を許すため、構文解析の段階で `UInt16` に変換すると情報が失われます。[Lean 4 コーディング規約](lean-style.ja.md)と[型の選び方](../docs/standards/reuse.ja.md)も参照してください。
2. **既存の成果を探す。** [再利用の棚卸し](../docs/records/reuse.ja.md)、Weblib 内、および Lean 同梱の `Init`・`Std`・`Lean` を調べ、Mathlib・CSLib・Batteries などの該当モジュールと前提条件および表現を少なくとも一つの識別例で比較します。意味が一致すれば再利用し、表現が異なる場合は変換と橋渡し定理を検討し、独自定義を残す場合は差が出る例または導入コストを記録します。
3. **供給元と費用を調べる。** `leanprover` と `leanprover-community` を優先調査先とします。どの組織でも管理者、保守状況、対象 Lean 版、ライセンス、導入コード、推移依存、ビルド時間、下流利用者への影響を確認します。それ以外の組織では選定理由と撤退計画も明記し、保守や権利関係が不明な場合は採用を見送ります。
4. **必要な範囲に限定する。** 利用する最小のモジュールだけを import します。テストやドキュメント専用の依存は通常の利用者から分離します。外部理論との接続例を示すだけであれば、[別環境での Mathlib 接続例](../examples/Mathlib/Language.lean)のように本体依存を増やさない構成を選びます。

## Lake パッケージを追加・更新・削除する

現行のビルドは GitHub リポジトリ直下にパッケージがある標準的な Lake 構成に対応しています。それ以外の配置を扱う場合は、検査スクリプトと Nix の取得処理を同時に拡張します。

1. 取得元のソースとビルド時に実行されるコードを確認します。ルートの [`lakefile.toml`](../lakefile.toml) に `[[require]]` を追加し、`name`、HTTPS の `git` URL、および 40 桁のコミットハッシュ `rev` を指定します。リポジトリのルートで `lake --keep-toolchain update <名前>` を実行し、[`lake-manifest.json`](../lake-manifest.json) の差分全体を確認します。
2. [`lean.json`](lean.json) に直接依存・推移依存を各 1 件ずつ登録します。`lakefile.toml`・`lake-manifest.json`・`lean.json` は必ず同時に更新します。ロックファイル上で `«test-dep»` とエスケープされていても、`lean.json` の `name` にはディレクトリ名の `test-dep` を使います。上流がタグやブランチを指定していても、各 `rev` には解決済みの 40 桁コミットを記録します。下記のコマンドで展開後ソースのハッシュを取得し、審査したリビジョンと一致することを確認します。
3. `spec` と `decide` には各層が直接 import する完全修飾モジュール名を列挙します。推移依存では両方を空リストにし、直接 import する場合は先にルートの直接依存へ昇格させます。更新時は前提条件・公開 API・ライセンス・推移依存の差分を再審査し、削除時は不要になった許可と記録を直ちに取り除きます（[`WeblibAudit.lean`](../tools/WeblibAudit.lean) は未使用の import 許可をエラーにします）。
4. 下記の検査を実行し、PR 上で Weblib メンテナに出所・許可範囲・導入効果の確認を依頼します。自分で `lean.json` に項目を足しただけでは信頼性の審査完了とはみなしません。ロールバックする際はコード・`lakefile.toml`・`lake-manifest.json`・`lean.json` を一括で戻します。

```sh
nix store prefetch-file --unpack --json "https://github.com/$repo/archive/$rev.tar.gz"
```

次は[隔離環境での試証記録](../docs/records/reuse.ja.md)からの登録例です。現在有効な一覧は [`lean.json`](lean.json) を参照してください。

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
    "decide": []
  }
]
```

## 原典と第三者の権利

[Apache-2.0](../LICENSE) が適用されるのは Weblib 独自の成果のみです。規格を読んで独自に記述した定義・証明と、原典の文法・表・抜粋・テストデータを転載または改変した箇所を明確に区別しなければなりません（MUST）。取り込む前に発行元、版、対象箇所のライセンス条件を確認し、必要な著作権表示をソースと配布物に残した上で、各インベントリの `rights` 欄に条件と利用形態を記録します。出所や許諾条件が不明な素材の転載は保留します。

たとえば IETF は [ABNF 定義](https://trustee.ietf.org/documents/trust-legal-provisions/code-components-list-3/)をコード部品（Code Components）に分類しています。[RFC 5234](../docs/progress/rfc5234.md) や [RFC 6901](../docs/progress/rfc6901.md) のように、版ごとの[発行時期と IETF Trust Legal Provisions](https://www.ietf-ipm.org/faq/) を確認して記録します。規格本文（Prose）や IETF 以外の標準化団体の文書については、それぞれの団体の条件に従います。

外部テスト集の取得元や固定リビジョンを変更するときもライセンスを再確認し、[`THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md#external-test-data) を更新します。Weblib を再配布する際は [`LICENSE`](../LICENSE) と該当する権利表示を同梱します。

## 汎用的な成果を還元する

- 数学的な結果は [Mathlib](https://leanprover-community.github.io/contribute/index.html)、形式言語や計算機科学の理論は [CSLib](https://github.com/leanprover/cslib/blob/main/CONTRIBUTING.md)、汎用データ構造の補題は [Lean・Std](https://github.com/leanprover/lean4) や [Batteries](https://github.com/leanprover-community/batteries)、テスト生成・縮小器は [Plausible](https://github.com/leanprover-community/plausible) への還元を検討します。Web 標準の版固定、条文解釈、適合性定義、相互運用の判断は Weblib 側に残します。
- 候補が見つかったら上流の現行ソースと進行中の PR・Issue を調査し、[`docs/records/upstream.ja.md`](../docs/records/upstream.ja.md)（および英語版 [`upstream.md`](../docs/records/upstream.md)）に Weblib 内の利用箇所、一般化した主張、提案先、既存成果との違い、次の確認事項を記録します。汎用補題から RFC 固有の型を外し、最小の import と小さな例で独立に証明できるか試します。
- 外部へ提案する前に、出所、ライセンス、投稿権限、および提案先の貢献ガイドラインを確認します。**自動エージェントは、外部リポジトリへの Issue・PR 作成や投稿を行う前に、必ず人間からの明示的な許可を得なければなりません（MUST）。** 上流での審査を待つ間も Weblib 内の開発は継続できます。
- 提案後は URL と審査結果を台帳に追記します。採用されたら対応リリースに対して上記の Lake 依存審査を実施し、利用箇所を移行してから重複コードを削除します。提案を見送る場合は理由と再検討の条件を残します。

## 信頼性と検査

```sh
bash tools/run-lean.sh tools/Policy.lean
lake test -- spec
lake test -- proofs
nix flake check -L --no-update-lock-file
```

- [依存検査](../tools/Policy.lean)は CI で Lake が設定を読む前に実行します。信頼済みの作業ツリーでは `lake exe policy` でも同じ Lean コードを実行できます。オフラインで `lakefile.toml`・`lake-manifest.json`・`policy/lean.json` の整合性を検査します。ローカルで Lake のパッケージ上書きを行っていない作業ツリーで実行します。Nix は SHA-256 でソースを取得し、サンドボックス内のビルド中だけ書き込み可能なコピーを Lake に渡します。固定出力ストア名にリポジトリ名と 40 桁コミットを含めることで、リビジョン変更時に古いハッシュのストアパスが再利用されるのを防ぎます。CI の GitHub Actions もフルコミットで固定し、ツールとフィクスチャの変更はすべてレビューします。
- [Lean 監査](../tools/WeblibAudit.lean)は、監査対象の全ローカルモジュールと監査補助モジュールが `.lake/build/lib/lean` 配下の所定の `.olean` に解決されることを確認し、層別の直接 import 許可、未使用許可の有無、外部定理を経由する推移的な公理依存を検査するとともに、`decisions` 向けにカーネル上の `Iff` 構造を抽出します。検索パス解決の照合だけでは既存のビルド成果物の改ざんまでは検知できないため、CI では必ずクリーンビルドを実行します。
- `lake test -- spec` は `Spec/` と `Weblib.lean` を監査し、`lake test -- proofs` はさらに `Decide/`・`WeblibDecide.lean` および監査対象の実例（`JsonRpcServer`・`Greeting`）を監査した上で、別環境の Mathlib 接続例（[個別手順で検査](../docs/standards/reuse.ja.md)）を除く全 `examples/` をコンパイル検査します。未使用の外部宣言、外部照合プロセス、ビルドスクリプトは Lean カーネルによる公理監査の対象外です。
- 人間のレビュアーが上記の残存する 5 つの穴（条文との対応粒度、アダプタ射影、生成器の網羅性、非決定仕様の引き締め、原典の権利関係）を確認し、[カバレッジ集計規約](coverage.ja.md)に従って形式証明とテスト観測を明確に区別して報告します。
