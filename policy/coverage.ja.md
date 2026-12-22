# 規格のカバレッジを測る

[規約一覧](README.ja.md) · [マイルストーン](../README.ja.md#マイルストーン) · [English](coverage.md) · [選定基準](scope.ja.md) · [対象一覧](../docs/progress/targets.md) · [外部照合の結果](../docs/progress/comparisons.md)

Weblib は版を特定した文書ごとに進捗を測ります。割合の基準は、**原典を読んで棚卸しした要件と操作**です。文章の行数や実装の正しさの確率を表すものではありません。要件の抜け、誤訳、弱すぎる契約は機械検査を通ることがあるため、原典と一覧を突き合わせてレビューします。

## 数字の読み方

README の上段は Internet Standards と WHATWG のうち、**着手**以降の段階に進んだ文書数です。下段は Spec の割合が高い順に最大 12 文書を表示します。表を開くと、各指標の分子・分母、文書別レポートへのリンク、全規格群の段階別内訳を確認できます。日英それぞれの PC 版とスマートフォン版を一度に生成します。

棚卸し途中の文書は、特定できた要件と操作だけを総数に含めます。たとえば [HTML](../docs/progress/whatwg-html.md#scopes) は着手段階で、SSE の行では 2 節を取り出して集計しています。証拠と比較元の基準はどの行でも共通です。範囲は重なることがあるため、行を足し合わせないでください。

たとえば [JSON Pointer](../docs/progress/rfc6901.md) の比較テストでは、文字列から取り出したキー列を JavaScript と nlohmann/json で照合します。存在しないメンバーを指す文字列でも、キー列への復号は成功します。この照合だけでは、文書から値を選ぶ要件は検証済みになりません。

| 指標 | 分子 | 分母 |
| --- | --- | --- |
| Spec | 監査した Spec の定義が対応し、未対応部分が残っていない要件 | 部分対応・未対応を含む全要件 |
| Impl | 関数、形式仕様、適合性の証明が揃った操作 | これから実装するものを含む全対象操作 |
| Interop | 指定した全条件が差分 PBT で実際に出現し、照合に成功した要件 | 比較テストがまだないものも含め、外部から観測できる要件 |

各文書のレポートでは Interop に数えた要件を、**既存実装のみ**、**独立モデルのみ**、**両方**に分けます。既存実装はライブラリや実行環境、独立モデルは[逐次ストア](../Interop/JsonRpc/store.mjs)など照合用に別途書いた解釈です。条件ごとに比較相手が異なる場合も、両方を使った要件は 1 件です。観測件数のリンクから条件ごとの比較相手を確認できます。

1文書内では各要件を1件として扱います。操作と要件は多対多で、共有する操作は該当する各文書で数えます。規格群は重複し、要件の粒度も文書によって異なるため、全体の制覇率として単純に足しません。

- **未着手（Not Started）**　対象に登録した段階です。棚卸しだけでは着手に数えません。
- **着手（In Progress）**　部分対応を含めた成果があり、形式化に未完の部分があります。
- **形式化済み（Formalized）**　未分類の節がなく、1件以上の対象要件がすべて Spec でカバーされています。
- **相互運用テスト済み（Interop Tested）**　形式化済みで、全対象操作に証明があり、比較可能な要件すべてを差分 PBT で検証しています。両方の分母が正であることを求めます。保証の範囲は記録した比較相手と入力に限ります。

未分類の節があれば3指標すべての分母を未確定（`?`）とします。対象が0件の指標は `—` です。固定のテスト集、使用例、単一実装のテスト、生成器が到達しなかった条件は Interop の分子に含めません。失敗・未実行のスイートがあればレポートの更新を止めます。一致件数・裁量に委ねられた事例・未対応件数は[別表](../docs/progress/comparisons.md)に示します。

## 文書の追加と改訂

一つの版と対象の節または安定した要件 ID を選び、固定した原典と未対応の要件を確認します。既存の根拠を探すには `python3 tools/progress find <id>` に文書 ID または宣言の完全修飾名を渡します。通常の条文の変更ではカタログを更新しません。

1. [取得した一覧](../standards/catalog.json)または[個別に選んだ一覧](../standards/selected.json)で ID を確認します。同じ対象の更新時は ID を維持し、併用する版は分けます。たとえば JSON Schema が参照する UUID は RFC 9562 によって廃止された RFC 4122 です。個別の対象として残しています。
2. 取得元と版を固定します。WHATWG にはコミット別スナップショットを使います。新しい文書ではまず一時ファイルに節を抽出します。

```sh
python3 tools/progress scaffold 'HTTP Semantics' 'RFC 9110' \
  https://www.rfc-editor.org/rfc/rfc9110.html numbered > /tmp/rfc9110.json
```

3. 原典の目次と抽出結果を照合します。`numbered` は HTML の節・付録 ID、`headings` は HTML の見出し ID、`draft` はテキストの番号付き見出しを読みます。番号のない本文、表、アルゴリズム、注記、規範的な付録も確認します。新形式では[抽出器](../tools/progress/sources.py)と小さなテストを先に追加します。
4. `standards/inventory/<id>.json` を作成します。`modules` は対応する Lean のトップレベルモジュール名、`uses` はモデルが利用するほかの文書 ID、`comparisons` はスイート別の比較範囲です。モジュールの共有と文書の循環参照を許します。[引用関係の一覧](../docs/standards/references.ja.md)は原典の引用や更新関係を別に管理します。JSON-RPC で RFC 8259 を採用したように、モデルの依存先と原典の引用先は異なる場合があります。
5. 未着手の要件も含めて原典全体を分類します。文書内で一意な ID を決め、独立に判断できる挙動を分けます。主体、義務の強さ、入力、例外、観測可能な結果を残します。大文字の規範語がない文法・意味論・エラー処理も対象です。SHOULD は推奨、MAY は許可として扱い、受理の必須条件とは区別します。
6. 版ごとに `rights.terms` に原典の条件、`rights.use` に利用方法を記録します。`rights.notice` は[第三者の権利表示](../THIRD_PARTY_NOTICES.md)の見出し ID です。例は [RFC 6901](../standards/inventory/rfc6901.json) の `rfc-6901` です。表示が不要と確認した場合だけ `null` を使います。CI は記入と参照先を検査し、許諾範囲は人が確認します。カバレッジには加算しません。
7. 根拠を登録して再生成します。分母の差分とコードの差分を個別にレビューし、要件の削除・分割・除外には理由を残します。割合を上げるために未対応の要件を削除してはいけません。ビルドの成功、import、成功した実例の件数だけでは加算しません。

### データ形式

各節には要件 ID と内容の組を並べます。要件のない節や未分類の節には、`info`（説明）、`exclude`（対象外）、`pending`（分類待ち）のいずれか一つと理由を書きます。説明と要件が混在する節では要件を残します。[RFC 6901 の全体例](../standards/inventory/rfc6901.json)も参照してください。

大きな文書では、[HTML の例](../standards/inventory/whatwg-html.json)のように未分類の見出し ID を `pendingSections` にまとめられます。`sections` と重複させず、合わせて原典の全見出しを網羅します。変更しない節と未対応の要件を残します。未分類が残る間、文書全体の割合は `?` です。部分的な割合を公開できるのは、含まれる節をすべて分類した名前付きの範囲だけです。任意の `scopes` に表示名と `sections` 内の見出し ID のリストを登録すると、その範囲も同じ基準で集計します。範囲内の要件を一つでも参照する操作を数えます。範囲は文書数や要件の総数に加算しません。

棚卸し記録のある依存先は `uses` に入れます。記録のない対象文書の規範に依存する場合は、対象 ID をキーとして `sourceRefs` に記録します。`url`、`sha256`、`format`、参照した見出し ID のリスト `sections` を固定し、すべての利用側で版を揃えます。棚卸しを始めたら版を確認して `uses` に移します。`dependents` は両方をたどります。参照しただけでは依存先の進捗に加算しません。

`headings` 形式で原文をそのまま利用するテストデータは、`excerpts` で節 ID と宣言済みの `Interop/<suite>/` 配下のテキストファイルを対応付けます。転載条件を確認してから追加します。`verify` はその見出しの下の `pre` ブロック全文と照合し、改行形式と前後の改行の違いだけを許します。変更を加えたものは別に管理します。[HTML からの抜粋](../Interop/Sse/stream.abnf)と [Lean 用に組み替えた文法](../Spec/Sse/Grammar.lean)が一例です。

```json
{
  "syntax": {
    "text": "Recognize the root and slash-separated tokens.",
    "spec": ["JsonPointer.Syntax", "JsonPointer.syntax_iff"],
    "pbt": ["JsonPointer.root", "JsonPointer.nested", "JsonPointer.rejected"]
  }
}
```

- `text` だけなら未対応です。`spec` に定義を含む Spec の完全修飾宣言名を列挙します。部分対応なら `gap` に未対応の範囲を書きます。関係を定義した上で、そこから従うと主張する性質を証明します。
- `pbt` に `スイート名.条件名` を列挙します。既定では比較対象かつ未検証です。外部から観測できない要件だけ `internal` に理由を書きます。比較元ごとの観測条件のまとめ方、件数の記録、失敗の再現は[外部照合の規約](interop.ja.md#観測条件ごとに出典を記録する)に従います。
- 各操作に `text` と1件以上の `requirements` を書きます。証明待ちのコードは `candidate` とし、分子には数えません。`function` と `contract` が `proof` の定理の型に両方現れることを確認します。対象要件の少なくとも一つで、同じ契約を Spec の根拠に登録します。Impl の関数、Spec 内の実行可能な定義、検査器で明示した Lean 標準の UTF-8 関数3個が対象です。仮定や証明の向きも確認します。片方向の逆関数の証明だけでは双方向の往復性は示せません。
- [Lean の監査](../tools/WeblibAudit.lean)で宣言名と位置を取り出し、許可外の公理への依存を検査します。選んだ定理が要件を十分に満たすかは原典を読んで判断します。

### 共有する規則の変更をレビューする

共有する規則を変えたら `python3 tools/progress dependents <id>` を実行します。`uses` と `sourceRefs` から直接・間接の利用箇所を調べられます。実際の import も確認します。影響を受ける公開 API ごとに違いが出る例を試し、版による違いがあれば両方の版で確認します。ID や件数が同じでも要件の意味の変更をレビューします。

### 検査と更新

リポジトリのルートで実行します。台帳の処理には Python 標準ライブラリを使い、比較テストの実行環境は Linux の Nix で固定します。

```sh
python3 tools/progress lint
python3 tools/progress dependents rfc5234
python3 tools/progress find JsonPointer.Derived.parse
python3 tools/progress find rfc6901/unescape
python3 tools/progress find JsonRpc.silent
python3 tools/progress verify
python3 -m unittest discover -s tools/progress
nix develop -c python3 tools/progress write
nix flake check -L
```

固定版、参照する見出し、抜粋など原典に関わる変更では `verify` を実行します。採用した原典を再取得し、SHA-256 と節 ID の集合を確認します。JSON Schema は配信用マークアップの揺れを避けるため、公式リポジトリのコミットを固定しています。Relative JSON Pointer は保存版のテキストで照合し、同じ版の HTML の節へリンクします。版を更新するときは、原典全体の差分と依存先への影響を確認してからハッシュを更新します。検査を通すためだけにハッシュを差し替えてはいけません。

`write` は証明の監査、使用例と全比較の検査を実行し、日英 README と[詳細レポート](../docs/progress/)を更新します。書き換えずに検査するときは `check` を使います。Git 作業ツリー内の Nix では、新しいファイルをステージするか `git add -N` で登録してから検査します。CI は証明と比較を実行した Nix ビルドの結果から再集計して、基準リビジョンとの差分を表示します。オンラインの原典照合は独立したステップです。

棚卸しの競合は安定した ID で突き合わせ、各要件を一度ずつ残します。README は進捗マーカーの外を編集します。マーカー内や生成レポートの競合は変更を統合してから一度再生成して解消し、`nix flake check -L` を実行します。

## マイルストーンの更新

[選定基準](scope.ja.md)に沿って対象を決めます。対象一覧を変更する方法は二つあります。

### 規格群を手で選ぶ

1. [自動収集した一覧](../standards/catalog.json)と[個別に選んだ一覧](../standards/selected.json)で文書 ID と原典の URL を調べます。新しい文書には安定した ID を付け、表題と重複のない HTTPS の URL を `standards/selected.json` に登録します。RFC の ID は `rfc` に番号を続けます。
2. [collections.json](../standards/collections.json) に表示順に ID を並べます。同じ ID を複数の規格群で 1 回ずつ使えます。規格群を新設するときは [`GROUPS`](../tools/progress/inventory.py) にも見出しを追加します。自動収集の規格群はカタログ側で決まります。
3. `python3 tools/progress lint` を実行して[レポートを再生成](#検査と更新)します。重複を除いた文書数の変化と、各規格群の件数の変化を別々に確認します。棚卸しは各文書の作業を始めるときに行えます。

たとえば[認証・認可の規格群](../docs/progress/targets.md#identity)では、自動収集済みの RFC 9110 を再利用し、RFC 9700 を個別に選んでいます。後者は Best Current Practice（BCP）で、Standards Track の絞り込みから外れます。分野別に選ぶときは、この条件を変えずに BCP、Informational、ほかの団体の仕様も含められます。

### 自動収集の一覧を更新する

自動収集の見直しを提案するときだけ、`python3 tools/progress refresh` で[カタログ](../standards/catalog.json)を再取得します。追加・削除・選定条件・ハッシュを確認します。個別に選んだ文書が自動収集の対象に入ったら、`standards/selected.json` からその項目を外し、規格群の ID は維持します。規格群や棚卸しで使う文書が自動収集から外れたら、個別の対象に移して手動の規格群に含めます。カタログを更新しても棚卸しで固定した版は変わりません。

- [RFC Index](https://www.rfc-editor.org/rfc-index.xml)　`obsoleted-by` がある文書を除外します。STD は現在 Internet Standard の RFC を文書単位で数えます。WG 別は `wg_acronym` ごとに Internet・Draft・Proposed Standard を集めます。JSON と JSONbis は別の WG です。
- [WHATWG](https://spec.whatwg.org/)　公式一覧の各文書を数えます。
- [CSS Snapshot 2024 §2.1](https://www.w3.org/TR/css-2024/#css-official) と [Unicode 17 §G](https://www.unicode.org/versions/Unicode17.0.0/#UAX_Changes)　CSS の公式定義リストと当該版の Unicode Standard Annexes を採用します。
