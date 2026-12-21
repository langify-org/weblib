# Migrate from the jsonrpc package

[JSON-RPC](README.md) · [日本語](migration.ja.md)

Follow the [Weblib installation instructions](../../README.md#use-weblib-in-lean). Projects using the previous `jsonrpc` package can keep their imports.

Replace `Message.request` with `Request.withId` and `Message.notification` with `Request.notification`. Update patterns from `.request` to `.withId`. The namespace stays `JsonRpc`.
