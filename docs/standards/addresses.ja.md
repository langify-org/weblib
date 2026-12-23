# バイト列から参照先まで

[ドキュメント](../README.ja.md) · [English](addresses.md) · [規格の地図](README.ja.md) · [ABNF を移す](porting.ja.md)

JSON のキーに `/` が入っていると、パスの区切りと区別する必要がある。さらに、そのキーを URI の中に書くと文字の表し方も変わる。この章では `京/a` を一段ずつ復元する。

```json
{
  "$defs": { "京/a": { "type": "integer" } },
  "$ref": "#/$defs/%E4%BA%AC%7E1a"
}
```

答えは `$defs` の中の一つのキー `京/a`。[動く例](../../examples/JsonSchema/References.lean)では、整数の `1` は通り、真偽値の `false` は拒否される。

| 段階 | その時点で見えているもの | 使う規格 |
| --- | --- | --- |
| JSON 文字列の復号 | `#/$defs/%E4%BA%AC%7E1a` | [RFC 8259 §7](https://www.rfc-editor.org/rfc/rfc8259.html#section-7) |
| URI の構成要素に分ける | 同じリソース。フラグメントは `/$defs/%E4%BA%AC%7E1a` | [RFC 3986 §§3, 5](https://www.rfc-editor.org/rfc/rfc3986.html#section-5) |
| パーセント符号をバイトに戻す | `2F 24 64 65 66 73 2F E4 BA AC 7E 31 61` | [RFC 3986 §2.1](https://www.rfc-editor.org/rfc/rfc3986.html#section-2.1) |
| UTF-8 として読む | `/$defs/京~1a` | [RFC 3629 §§3–4](https://www.rfc-editor.org/rfc/rfc3629.html#section-4) |
| ポインターをキー列として読む | `["$defs", "京/a"]` | [RFC 6901 §§4, 6](https://www.rfc-editor.org/rfc/rfc6901.html#section-6) |

最後の行はポインターの意味を説明している。実際の [Schema の索引](../../Spec/JsonSchema/Document/References.lean)はあらかじめエスケープしたパスをキーとするため、参照するたびに木をたどる必要はない。

この順番には意味がある。`%7E1` を先に `~1` に戻すからこそ、ポインターの規則で `/` が一つのキーに含まれる。最初から `/` に置き換えると `京` と `a` の 2 階層を指してしまう。

## UTF-8 の文法と Lean の符号化

[RFC の文法](../../Spec/Utf8/Grammar.lean)は一文字を 1〜4 オクテットに分ける。先頭だけでは決まらない。たとえば `ED` の直後の上限は `9F` で、これを越えるとサロゲートに入る。`F4` の直後の上限は `8F` で、それを越えると U+10FFFF を越える。過長な表現にも同様の制限がある。

```lean
import Weblib

example (b : ByteArray) :
    b.validateUTF8 = true ↔ Utf8.Valid b :=
  Utf8.validate_iff b

example (b : ByteArray) :
    Utf8.Valid b ↔ ∃ s : String, s.toUTF8 = b :=
  Utf8.valid_iff_encodes b
```

[`character`](../../Spec/Utf8.lean) は一文字の生成規則を満たす列と Lean の `Char` の符号化がちょうど一致することを示す。[`star_map_iff`](../../Spec/Abnf.lean) がそれを任意の長さに持ち上げる。文字を終端とする JSON Pointer でも同じ補題を使う。

[JSON の `Wire.valid`](../../Spec/JsonText/Wire.lean) から受信するバイト列の条件が分かる。[`parseBytes_invalid`](../../Decide/JsonTextDecide.lean) は不正な UTF-8 を参照パーサーが拒否することを示す。ただし、JSON ソースに書いた `"\uD800"` 自体は ASCII で送れる。単独のサロゲートをスカラーに戻せるかは[次の判定](../json/README.ja.md)になる。先頭の BOM も UTF-8 では正当で、JSON の送信規則が禁じる。

## URI の構文と相対参照の解決

[汎用文法](../../Spec/Uri/Grammar.lean)では三つの述語を使い分ける。

`Reference` は相対参照も含む。`Syntax` はスキームを要求する。そこからフラグメントを除いたものが §4.3 の `Absolute` だ。

| 文字列 | `Reference` | `Syntax` | `Absolute` |
| --- | --- | --- | --- |
| `../a` | ○ | × | × |
| `x:#` | ○ | ○ | × |
| `x://a:65536/` | ○ | ○ | ○ |
| `a b` | × | × | × |

[`resolve_iff`](../../Spec/Uri/Resolution.lean) は、文法に合う絶対基底と参照から得る結果を、各成分が満たす五つの条件 `Transform` で特徴付ける。§5.2.2 の strict を選んだ。たとえば同じ `http` スキームでも `http:g` はスキームを明示した参照として扱う。基底に `?q` がある場合、空の参照はそのクエリを継承し、`?` は空のクエリに置き換える。

[構成要素の分割](../../Spec/Uri/Components.lean)と[パスの処理](../../Spec/Uri/Path.lean)の間ではまだ復号しない。`a%2Fb/../g` の最初の一要素は `a%2Fb` 全体だ。`%2e%2e` と `..` もこの段階では異なる。`Path.normal` と `Path.idempotent` は、処理後にドットだけの特殊な要素が残らず、もう一度適用しても変化しないことを保証する。

## フラグメントと索引の対応

[パーセント復号](../../Spec/Uri/Percent.lean)は一回だけ行う。`%252F` は `%2F` になる。`%FF` は正しいパーセント表記だが、単独では UTF-8 にならない。ここで [Schema のアドレス](../../Spec/JsonSchema/Document/Address.lean)は得られない。この場合、インスタンスが不適合だとは結論できない。

[`Identifies.layout_iff`](../../Spec/JsonSchema/Document/Address.lean) は成分の境界を文法だけで定めてアドレスを特徴付ける。`x:/a` を基底に `/.//new-host` を解決すると、authority のないパス `//new-host` が得られる。`x://new-host` と書くと authority が生じるため `resolveAddress` は `none` を返す。絶対基底と構文に合うフラグメントだけの参照については、[`resolveAddress_pointer_iff`](../../Spec/JsonSchema/Document/References.lean) が、アドレスにパスの符号化が入ることと `JsonPointer.decodeFragment` がそのパスを返すことの同値を示す。生成した表記のほか `#/a%7E1b` なども扱える。

[`fragment_roundtrip`](../../Spec/JsonPointer/Fragment.lean) はどのキー列でもフラグメントから元に戻ることを示す。[`static_pointer`](../../Spec/JsonSchema/Document/References.lean) はさらに、生成したフラグメントによる静的参照が直接の索引検索と一致することを示す。空のキー、`/`、`~`、`%`、非 ASCII 文字に特別な仮定は要らない。

```lean
import Weblib
open JsonSchema.Draft202012

example (abs : Uri.Absolute base) (path : List String)
    (index : Index) (scope : List String) :
    target resolveAddress index scope base ("#" ++ JsonPointer.fragment path) false =
      index.lookup (base, JsonPointer.encode path) :=
  static_pointer abs path
```

ここで `false` は静的参照を表す。定理は索引に該当項目がない場合にも成立する。索引そのものが任意の JSON の走査と等しいか、動的アンカーがどこへ再束縛されるかは別の問いだ。一般の JSON 文書にこのフラグメントの解釈を一律に適用することもできない。

## 例と一般定理の範囲

```sh
lake build Weblib JsonTextDecide JsonSchemaDecide
lake env lean examples/Utf8.lean
lake env lean examples/Uri.lean
lake env lean examples/JsonPointer.lean
lake env lean examples/JsonSchema/References.lean
```

- [RFC 3986 §5.4 の 42 例](../../examples/Uri.lean)は参照解決の結果を `#guard` で確認する。
- [JSON Schema の公開事例](../../Interop/JsonSchema/suite.mjs)は URI 47 件、URI 参照 25 件、JSON Pointer 34 件の構文を照合する。こちらは `nix run .#jsonschema` で実行する。
- [URI の生成事例](../../Interop/Uri/Generate.lean)は下表の操作を扱う。`nix develop .#uri -c lake test -- Uri` で実行できる。[比較相手と範囲](../../Interop/README.ja.md)も参照。

## URI を扱う

`import UriDecide` と `open Uri` を使う。たとえば `parse "x://h:?"` は authority にコロンを残し、クエリには `some ""` を返す。`parseAuthority "h:"` でポートも空文字列と分かる。RFC 3986 のポートの桁数には上限がない。

[`port_iff`](../../Spec/Uri/Authority.lean) は空のポートと [1 桁以上の ASCII 十進数](../../Spec/Abnf/Decimal.lean)を分ける。`build` は表記を保つ。`normalize` はスキームの規則に従い、既定ポートが 80 なら `:` や `:00080` を省ける。[構文に合う `:65536`](../../examples/Uri.lean) も、どの TCP 方針でも `Contact` を満たさない。

| 操作 | 証明した性質 |
| --- | --- |
| [`parse`、`build`](../../Decide/UriDecide/Parse.lean) | [`split_iff`](../../Spec/Uri/Partition.lean) により ABNF の導出と同じ一意な分割が得られる。どちらも成功すれば往復できる。曖昧な構成は組み立て時に拒否する。 |
| [`establish`](../../Decide/UriDecide/Base.lean) | 文書内の指定、外側の文書、最後の取得先、既定値の順に基底を選ぶ。相対指定は外側の基底で解決し、フラグメントのない絶対 URI を得る。 |
| [`resolve`](../../Spec/Uri/Resolution.lean)、[`resolveCompat`](../../Decide/UriDecide/Base.lean) | 厳密な解決と、大文字小文字を無視して同じスキームの繰り返しを許す解決を選べる。解決後のパスが authority なしで `//` から始まる場合もある。元の成分を復元できるかは `build` で検査する。 |
| [`normalize`](../../Decide/UriDecide/Normalization.lean) | `generic` はスキームとホストを小文字にし、符号化を揃え、ドットセグメントを除く。`%2F` は符号化されたまま残す。既定ポートやホスト、パスの扱いにはスキームの規則を渡せる。 |
| [`compareRefs`、`retrieval`](../../Decide/UriDecide/Comparison.lean) | 各参照をそれぞれの基底で解決し、取得時はフラグメントを除く。プロトコル上の別名には、アクセス結果とスキーム上の根拠の両方を要求する。不一致でも別リソースとは断定できない。同一文書なら再取得先を返さない。 |

[名前の処理](../../Spec/Uri/Names.lean)には登録情報、IDNA 変換、メディア型ごとの解釈を渡す。未知のアドレス形式には `unsupported` を返す。[利用側の方針](../../Spec/Uri/Access.lean)には表示・公開・TCP 接続・バックエンドでの復号の判断がある。実際の解決先の数値、区切り文字、バイナリを許す範囲、保存先の制約を渡す。表示用の値にはホストとポートだけが入る。証明の対象はこの入力に基づく判断で、台帳や名前解決、IDNA、バックエンド自体の正しさは利用側が担う。通信は行わない。

Schema の既定の索引はリソース URI を文字列で比較する。[RFC 3986 §6](https://www.rfc-editor.org/rfc/rfc3986.html#section-6) の比較方法すべて、スキーム固有の規則、DNS、ネットワーク取得、IRI への拡張は扱わない。再合成で構成要素が変わる場合は索引に使わない。たとえば基底 `x:/a` と参照 `/.//new-host` の組では、パス `//new-host` を authority と読み替える危険がある。
