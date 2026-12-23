# インベントリとカバレッジ集計規約

[規範ポリシー体系](README.ja.md) · [English](coverage.md) · [マイルストーン](../README.ja.md#マイルストーン) · [選定基準](scope.ja.md) · [対象一覧](../docs/progress/targets.md) · [外部照合の結果](../docs/progress/comparisons.md)

Weblib は版を固定した文書単位で進捗を計測します。割合の基準は、**原典を読んで棚卸しした要件と操作**であり、本文の行数や実装の正しさの確率を表すものではありません。要件の抜け、誤訳、弱すぎる契約は機械検査を通過しうるため、必ず原典とインベントリを突き合わせてレビューします。

## 数字の読み方

README の上段は Internet Standards と WHATWG のうち、**着手（In Progress）** 以降の段階に進んだ文書数です。下段のチャートは `Spec` カバレッジが高い順に最大 12 文書を表示します。表を展開すると、各指標の分子・分母、文書別レポートへのリンク、全規格群の段階別内訳を確認できます。同一のコマンドから日英それぞれの PC 版・モバイル版チャートを生成します。

棚卸し途中の文書は、特定済みの要件と操作だけを総数に加えます。たとえば [HTML](../docs/progress/whatwg-html.md#scopes) は着手段階であり、SSE の行では 2 節分を取り出して集計しています。証拠と比較元の基準はどの行でも共通です。スコープどうしは重複しうるため、行を足し合わせないでください。

たとえば [JSON Pointer](../docs/progress/rfc6901.md) の生成テストは、文字列から復号したキー列を JavaScript と nlohmann/json で照合します。文書内に存在しないメンバーを指す文字列でもキー列への復号は成功するため、このテストだけでは「文書から値を選択する」要件の証拠にはなりません。

| 指標 | 分子 | 分母 |
| --- | --- | --- |
| Spec | 監査済みの `Spec` 宣言が対応し、未対応の `gap` が残っていない有効要件 | 部分対応・未対応を含む特定済みの有効プロトコル要件（要件単位の `exclude` を除く） |
| Impl | `function`・`contract`・監査済みの適合性定理 `proof` が揃った操作 | 未実装・未証明を含む全対象操作 |
| Interop | 指定した全観測条件が差分 PBT で実際に出現して照合に成功し、かつ [`policy/peers.json`](peers.json) の審査済み外部実装（`implementation`）を少なくとも 1 つ含む要件 | 比較テスト未作成のものを含む、外部から観測可能な全有効要件 |

各文書のレポートでは差分 PBT で観測された要件を、**既存実装のみ（implementation）**、**独立モデルのみ（model）**、**両方（both）** に区分します。既存実装は [`policy/peers.json`](peers.json) に登録された第三者のライブラリや実行環境、独立モデルは[逐次ストア](../Interop/JsonRpc/store.mjs)のようにリポジトリ内で別途記述した解釈です。**独立モデルのみの照合はレポートに記録されますが、`Interop` カバレッジの分子には一切加算されません。** 両方を使った要件は `Interop` に 1 件として数えます。観測件数のリンクから条件ごとの比較相手を確認できます。

1 文書内では各要件を 1 票として扱います。操作と要件は多対多で対応し、複数の文書で共有される操作は該当する各文書で計上します。規格群の重複や文書ごとの粒度の違いがあるため、群どうしを足し合わせて「Web 全体の制覇率」とみなしてはなりません。

- **未着手（Not Started）**: 対象に登録した段階です。インベントリを作成しただけでは着手に数えません。
- **着手（In Progress）**: 部分対応を含む何らかの証拠があり、形式化に未完の部分が残っている段階です。
- **形式化済み（Formalized）**: 未分類の節がなく、1 件以上の対象要件がすべて `Spec` でカバーされた段階です。
- **相互運用テスト済み（Interop Tested）**: 形式化済みであり、全対象操作に証明があり、比較可能な全有効要件を審査済みの外部実装（`policy/peers.json`）との差分 PBT で検証した段階です。`Impl` と `Interop` の両方の分母が正であることを求め、独立モデルのみでは到達できません。保証の範囲は記録した比較相手と入力集合に限られます。

未分類の節が 1 つでも残っている間、文書全体の 3 指標はすべて未確定（`?`）になります。分母が 0 の指標は `—` と表示します。固定のテストコーパス、使用例、単一実装のみのテスト、生成器が一度も到達しなかった条件は Interop の分子に含めません。失敗またはスキップされたスイートがある状態では新しいレポートを公開できません。公開テスト集や差分実行の結果は[比較レポート](../docs/progress/comparisons.md)に別掲し、観測条件ごとの生のヒット数は `<details>` 内に折りたたみます。各文書レポート（`docs/progress/<id>.md`）は、記録された比較相手のバグと別契約の境界を **Peer divergences and contract boundaries** 表として掲出します。

## 文書の追加と改訂

1. [`standards/catalog.json`](../standards/catalog.json) または [`standards/selected.json`](../standards/selected.json) で文書 ID を確認します。同じ対象の更新時は ID を維持し、併用する異なる版は別文書として扱います。JSON Schema Validation が参照する RFC 4122（RFC 9562 で廃止）のように、他規格から引用される旧版も名前付きの規格群で保持します。
2. 不変の取得元を選び版を固定します。WHATWG の仕様には 40 桁コミットのスナップショット URL を使います。新しい文書ではまず一時ファイルに見出し構造を抽出して確認します。

```sh
lake exe progress scaffold 'HTTP Semantics' 'RFC 9110' \
  https://www.rfc-editor.org/rfc/rfc9110.html numbered > /tmp/rfc9110.json
```

3. 原典の目次と抽出結果を照合します。`numbered` は HTML の節・付録 ID、`headings` は明示された HTML 見出し ID、`draft` はプレーンテキストの番号付き見出しを読み取ります。番号のない本文、継続段落、表、アルゴリズム、注記、規範的な付録も確認します。新しいレイアウトに対応する場合は、原典の分類を始める**前に** [`tools/Progress/Sources.lean`](../tools/Progress/Sources.lean) を拡張し、小さなフィクスチャテストを追加しなければなりません（MUST）。抽出コマンドの成功だけでは網羅性の証明になりません。
4. `standards/inventory/<id>.json` を作成します。`modules` に対応する Lean のトップレベルモジュール群、`uses` にモデルが利用するほかの採用文書 ID、`comparisons` に各外部照合スイートの比較範囲、`divergences` に外部実装のバグや契約境界を裁定する `Spec` 定理と最小再現入力を記載します。モジュールの共有と文書間の循環参照は許容されます。[引用関係の一覧](../docs/standards/references.ja.md)は原典の書誌引用や改訂関係を独立に追跡するものであり、JSON-RPC で RFC 8259 を採用したようにモデルの依存先として新しい版を選ぶこともできます。
5. **全見出しを網羅し、分母を保護する。** 未着手の節や未実装の要件をそのまま残して原典全体の見出しを分類します。文書内で安定した一意の要件 ID を付け、独立に判定できる挙動は分割して、一部の分岐の通過が未モデル化部分を隠さないようにします。主体、規範語の強さ、入力、例外、観測可能な結果を保持し、大文字の規範語がない文法・意味論・失敗処理も漏らさず含めます。`SHOULD`（推奨）と `MAY`（許可）は妥当性の必須条件と区別します。import の存在、ビルドの成功、例題の通過件数から完了を推測してはならず、**カバレッジ率を良く見せるために未対応の要件を削除・統合してはなりません（MUST NOT）**。
6. 版ごとに `rights.terms` に原典の条件、`rights.use` に Weblib での利用内容を記録します。`rights.notice` には [`rfc6901.json`](../standards/inventory/rfc6901.json) の `rfc-6901` のように [`THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md) の見出し ID を指定し、表示不要と確認できた場合にのみ `null` を使います。CI が記入とアンカーを検査し、法的な許諾範囲は人間が確認します。権利記録自体はカバレッジに加算されません。
7. 証拠を登録してレポートを再生成します。分母の差分とコードの差分は個別にレビューし、要件の削除・分割・除外を行った場合はすべての理由を PR 説明に記録します。同じインベントリに対する並行変更を統合する際は、安定した要件 ID をキーにマージし、各要件が重複なく 1 回ずつ残るようにします。

### データ形式

各節には名前付きの要件オブジェクトを並べるか、`info`（説明のみ）、`exclude`（理由付きの対象外）、`pending`（分類待ち）のいずれか 1 つだけを置きます。分類の説明文は空であってはなりません（MUST）。1 つの節の中にプロトコル要件と、プロトコル仕様の範囲外であるホスト UI・運用体制・管理手続の散文が混在する場合は、節を要件マップとしたまま該当項目にのみ `"text"` と `"exclude": "<理由>"` を記載します（節内の全項目が対象外であれば節レベルで `exclude` に分類します）。要件単位の `exclude` は監査のため自動生成レポートの表と除外件数に表示され、プロトコルの分母および `operations` からは除かれます。また CI のステップサマリーは `Spec`・`Impl`・`Interop` の分母と並べて `Excluded` 件数の増減を報告します。完全な例は [`rfc6901.json`](../standards/inventory/rfc6901.json) を参照してください。

大きな文書では、[`whatwg-html.json`](../standards/inventory/whatwg-html.json) のように未分類の見出し ID を `pendingSections` に列挙できます。`sections` と重複なく合わせて原典の全見出しを網羅しなければなりません（MUST）。未分類の節が残る間、文書全体の割合は `?` となります。任意の `scopes` に表示名と分類済み `sections` 内の見出し ID リストを登録すると、その部分範囲を同じ基準で集計できます（範囲内の要件を 1 つでも参照する操作を含めます）。スコープを追加しても全体の文書数や要件総数は増えません。

インベントリがある依存先は `uses` に記録します。まだインベントリがない対象文書の特定アルゴリズムに依存する場合は、対象 ID をキーとして `sourceRefs` に追加し、`url`・`sha256`・`format`・参照見出しリスト `sections` を固定します。すべての利用側で同一の版に揃えなければなりません（MUST）。後からその文書のインベントリを作成した際は版を確認して `uses` へ移行します。`lake exe progress dependents <id>` は `uses` と `sourceRefs` の双方をたどります。`sourceRefs` の登録だけでは参照先のカバレッジになりません。

`headings` 形式の原典では、`excerpts` で節 ID と宣言済みの `Interop/<suite>/` 配下のテキストファイルを対応付けられます。転載条件を確認してから追加してください。`lake exe progress verify` は該当見出し直下の `<pre>` ブロック全文と照合し、改行コードと前後の空行の差だけを許容します。Lean 向けに手を加えた文法は別ファイルで管理します（[HTML からの抜粋](../Interop/Sse/stream.abnf)と[組み替えた文法](../Spec/Sse/Grammar.lean)を参照）。

```json
{
  "syntax": {
    "text": "Recognize the root and slash-separated tokens.",
    "spec": ["JsonPointer.Syntax", "JsonPointer.syntax_iff"],
    "pbt": ["JsonPointer.root", "JsonPointer.nested", "JsonPointer.rejected"]
  }
}
```

- `text` のみの要件は未対応、`text` と `exclude` を持つ項目は混在節内の監査済みスコープ外項目です。`spec` には公開（非 `private`）された `Spec` の完全修飾宣言名（少なくとも 1 件の非定理定義を含む）を列挙します（[`private` 宣言の扱い](lean-style.ja.md#公開-api-の安定性と-private-宣言の扱い)を参照）。`spec`・`operations`・`divergences` から参照される宣言はすべて、当該文書の `modules` または推移的な `uses` 先の `modules` に属さなければなりません（MUST）。未対応の範囲が残る場合は `gap` に内容を明記して部分対応（分子への計上は 0）とします。関係を定義した上で、主張する帰結は別の定理として証明します。
- `pbt` には `スイート名.条件名` を列挙します。既定では比較可能かつ未検証の扱いとなります。`Interop` の分子に加算されるのは [`policy/peers.json`](peers.json) の審査済み外部実装（`implementation`）を含む要件のみであり、独立モデルのみの観測は加算されません。外部から観測可能な振る舞いを持たないプロトコル要件に限り `internal` に理由を記載します。外部実装のバグや別契約との相違は、必須 6 項目（`peer`・`section`・`kind`・`input`・`theorem`・`note`）を揃えた `divergences` として記録します。`kind` は `"bug"`（比較相手が自身の対象規格から逸脱）または `"contract"`（MIME RFC 2045/2231 や WHATWG Fetch/MIMESniff など別の規格・回復プロファイルを実装）でなければならず（MUST）、`input` には具体的な最小再現入力文字列、`theorem` にはその再現入力に対する規格上の解釈を証明する監査済みの公開 `Spec` 定理を指定します。各文書レポート（`docs/progress/<id>.md`）は `divergences` を主要なレビュー表（**Peer divergences and contract boundaries**）として表示します。比較 API の選定、偏りのない生成器、純粋一致の差分 PBT、比較相手の登録、シード固定、反例の扱いは[外部照合・差分 PBT 規約](interop.ja.md)に従います。
- `operations` の各操作には `text` と 1 件以上の `requirements` を書きます。未証明の実装は `candidate` に記録し、分子には数えません。計上には `function`・`contract`・`proof` の 3 点が必須です。`proof` の定理の型には `function` と `Spec` の `contract` の両方が現れなければならず（MUST）、かつその `contract` が対象 `requirements` の少なくとも 1 件の `spec` に含まれていなければなりません。関数には `Impl` の関数、`Spec` 内の実行可能な定義、および（`rfc3629` または `uses` でそれに依存する文書に限り）[`tools/Progress/Evidence.lean`](../tools/Progress/Evidence.lean) が明示的に認める Lean 標準の UTF-8 プリミティブ 3 個を指定できます。レビュアーは定理の前提条件と向き（片方向の逆関数だけでは双方向の往復性を示せないことなど）を確認します。
- 宣言名とソース位置は [`tools/WeblibAudit.lean`](../tools/WeblibAudit.lean) が公理監査と同時に収集します。機械検査が確認するのはシンボルの実在と型参照であり、選んだ定理が条文の意味を過不足なく表しているかは人間が原典と照合します。

### 検査と更新

リポジトリのルートで実行します。`nix develop` で Lean と `sha256sum`、原典取得用の curl、RFC 索引用の XMLStarlet を利用できます。全スイートの照合には `nix develop .#interop` を使います。

```sh
lake exe progress lint
lake exe progress dependents rfc5234
lake exe progress find JsonPointer.Derived.parse
lake exe progress find rfc6901/unescape
lake exe progress find JsonRpc.silent
lake exe progress verify
lake lean tools/Tests/Progress.lean
nix develop .#interop -c lake exe progress check
nix develop .#interop -c lake exe progress write
nix flake check -L
```

`find` には文書 ID も指定できます。`verify` は採用した原典と `sourceRefs` を取得し、SHA-256・節 ID の集合・`excerpts` を照合します。JSON Schema は配信マークアップの揺れを避けるため公式リポジトリのコミット固定 HTML を用い、Relative JSON Pointer は保存版テキストで照合しつつ同版の HTML 節へリンクしています。原典のピンを更新する際は差分全体と依存先への影響を精査し、**検査エラーを消すためだけに新しいハッシュを受け入れてはなりません（MUST NOT）**。

`write` は公理監査、実例、全外部照合を実行した上で、`README.md`・`README.ja.md`・[`docs/progress/`](../docs/progress/) を更新します。README の手書き文章は必ず `<!-- progress:start -->` と `<!-- progress:end -->` の外側に置き、自動生成領域のマージ競合は手編集ではなく再生成で解決します。ファイルを書き換えずに乖離だけを検出するときは `check` を使います。Git 作業ツリーで Nix 検査を走らせる前に、新規ファイルはステージするか `git add -N` で認識させてください。

## マイルストーンの更新

追跡対象は[選定基準](scope.ja.md)に従って決めます。対象一覧の変更経路は次の 2 通りです。

### 規格群を手で選ぶ

1. [`standards/catalog.json`](../standards/catalog.json) と [`standards/selected.json`](../standards/selected.json) で文書 ID と URL を確認します。新しい文書は安定した ID（RFC は `rfc`＋番号）で表題と一意な HTTPS URL を `standards/selected.json` に追加します。
2. [`standards/collections.json`](../standards/collections.json) に読む順序で ID を並べます。同じ ID を複数の規格群に 1 回ずつ含めて構いません。規格群を新設するときは [`groupTitles`](../tools/Progress/Catalog.lean) にも見出しを追加します。自動収集群の所属はカタログ側で決まります。
3. `lake exe progress lint` を実行して[レポートを再生成](#検査と更新)します。重複を除いた文書総数の変化と、各規格群の件数変化を分けて確認します。インベントリの作成はその文書の形式化を始めるときで構いません。

たとえば[認証・認可の規格群](../docs/progress/targets.md#identity)は、カタログ内の RFC 9110 を再利用しつつ、`selected.json` から Best Current Practice（BCP）である RFC 9700 を加えています。分野別の規格群では、自動収集フィルタを変えずに BCP や Informational、他団体の仕様を含められます。

### 自動収集の一覧を更新する

通常の条文作業ではグローバルカタログを触らず、自動収集対象の見直しを提案するときに限り `lake exe progress refresh` で [`standards/catalog.json`](../standards/catalog.json) を更新します。追加・削除・選定条件・ハッシュをレビューしてください。個別選択していた文書がカタログに入った場合は `standards/selected.json` から除いて `standards/collections.json` の ID を維持し、逆に規格群やインベントリで必要な文書がカタログから外れた場合は `standards/selected.json` に移して手動の規格群に含めます。カタログを更新しても各インベントリが固定している版は変わりません。

- [RFC Index](https://www.rfc-editor.org/rfc-index.xml) — `obsoleted-by` を持つ文書を除外。STD は現在 Internet Standard の RFC を文書単位で集計し、WG 別は `wg_acronym` ごとに Internet・Draft・Proposed Standard を集計（JSON と JSONbis は別 WG）。
- [WHATWG](https://spec.whatwg.org/) — 公開一覧の 1 項目を 1 文書として集計。
- [CSS Snapshot 2024 §2.1](https://www.w3.org/TR/css-2024/#css-official) と [Unicode 17 §G](https://www.unicode.org/versions/Unicode17.0.0/#UAX_Changes) — CSS の公式定義リストおよび当該バージョンの Unicode Standard Annexes を採用。
