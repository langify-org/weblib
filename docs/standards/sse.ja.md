# Server-Sent Events を受信する

[Weblib](../../README.ja.md) · [English](sse.md) · [節ごとの進捗](../progress/whatwg-html.md#scopes)

`Sse.start` に最終 URL のオリジンを渡します。バイト列が届くたびに `feed` を呼ぶと、次回に渡す状態と、今回発生した通知だけが順番に返ります。`retry` は待ち時間をミリ秒で更新し、`dispatch` はメッセージの配信を予約します。

```lean
import SseDecide

open Sse

#eval show Trace from
  let (s, a) := (start "https://example.org").feed "id: 7\r\n\r\nretry: 1500\r".toUTF8
  let (t, b) := s.feed "\ndata: first\ndata: 京\n\ndata: pending".toUTF8
  ⟨a ++ b, t.finish⟩
```

最初のチャンクで空行を読み、メッセージを送らずに ID `7` を確定します。続く CR の時点で `retry 1500` が返ります。次のチャンク先頭の LF は同じ改行の続きです。配信を予約するのは、種類が `message`、ID が `7`、データが `"first\n京"` の 1 件です。末尾の未完のデータは破棄し、`finish` で確定済みの ID と待ち時間を取り出します。

## 同じバイト列を二つの観点で調べる

- **送信側が [HTML §9.2.5](https://html.spec.whatwg.org/commit-snapshots/dfb63a41172a0a91253f9165cf6db69cd6a396ca/#parsing-an-event-stream) を満たすか**　[`validWire`](../../Decide/SseDecide/Grammar.lean) は、UTF-8 と Unicode スカラー値上の [ABNF 文法](../../Spec/Sse/Grammar.lean) を検査します。パラメーターを分離済みの MIME 型は `mediaType` で検査します。
- **受信側が [§9.2.6](https://html.spec.whatwg.org/commit-snapshots/dfb63a41172a0a91253f9165cf6db69cd6a396ca/#event-stream-interpretation) に従うと何を受け取るか**　[`read`](../../Decide/SseDecide.lean) は任意のバイト列を [Encoding Standard の UTF-8 復号手順](https://encoding.spec.whatwg.org/commit-snapshots/12e5ae955f719d0cbb597547af9e1c68b28db923/#utf-8-decoder)で読み、先頭の BOM を一つだけ取り除き、完結した行を処理します。`data:\n\n` では空文字列を送り、データ行がない場合は何も送りません。

正しい UTF-8 でもこの区別が効きます。`data:x\r\n` は文法上、CR と LF を別々に導出できるため受理されます。受信側は CRLF を一つの改行として扱うので、`x` を送るにはもう一つ LF が必要です。

[実行可能な例](../../examples/Sse.lean)には冒頭のコードも含まれます。`80 80` は厳密な検証では不正なバイト列ですが、受信側では二つの U+FFFD になります。先頭の BOM は [UTF-8 decode の手順](https://encoding.spec.whatwg.org/commit-snapshots/12e5ae955f719d0cbb597547af9e1c68b28db923/#utf-8-decode)で処理します。[`Wire.decodes`](../../Spec/Sse.lean) は、送信側の文法に合う入力ではこの BOM の扱いを除いて両方の復号が一致することを示します。

[`Milliseconds`](../../Spec/Sse/Events.lean) は URI の数値ポートと同じ [ASCII 十進数の定義](../../Spec/Abnf/Decimal.lean)を使います。`000` は待ち時間をゼロにします。空文字列、`1_000`、全角数字は待ち時間を変えません。

## 証明したこと

[`Parser.feed_iff` と `read_iff`](../../Decide/SseDecide.lean) が分割受信と一括受信の関数をそれぞれ [`Advances` と `Interprets`](../../Spec/Sse.lean) に結びます。`Parser.feed_chunks` は分割方法によらず再開時の状態と出力順が一致することを、`chunk_invariant` は `readChunks` が連結した入力への `read` と一致することを示します。BOM・文字・CRLF の途中での分割、空のチャンクや不正なバイトも含みます。

オリジンの指定とタスクの実行は呼び出し側が担当します。タスク実行時に接続が閉じているかを [`deliver`](../../Decide/SseDecide/Events.lean) に渡します。通信、再接続、ブラウザの EventSource API は今回の 2 節の対象外です。[外部実装との比較](../../Interop/README.ja.md)で確認した項目も参照してください。
