# 旧 `jsonrpc` パッケージからの移行

[JSON-RPC](README.ja.md) · [English](migration.md)

[Weblib の導入手順](../../README.ja.md#lean-で使う)に沿って依存先を変更する。従来の `jsonrpc` パッケージと同じ import 名を使える。

`Message.request` を `Request.withId` に、`Message.notification` を `Request.notification` に変更する。パターンマッチの `.request` も `.withId` に変わる。名前空間は `JsonRpc` のまま。
