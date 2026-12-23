import HttpDecide.ContentType
import HttpDecide.Entity

/-!
# Reading a multipart representation
RFC 9110 §8.3.3. The transport gives the size of the coded slice.
Decode it before extracting the parts. Apply MIME header processing
only inside the parts. No payload is interpreted as text.
-/

namespace Attachments
open Http Http.Multipart

private def mixed : Media :=
  ⟨⟨bytes "multipart", bytes "mixed"⟩, [(bytes "Boundary", bytes "Aa:1")]⟩

/-- Inspecting the recovered fields of a part never consumes the next
message. The content decoder can fail or change lengths. -/
theorem isolated (accepted : readBody coded.length decode mixed (coded ++ later) = some (ps, rest))
    (replacement : Octets) :
    rest = later ∧ readBody coded.length decode mixed (coded ++ replacement) =
      some (ps, replacement) := by
  rw [readBody_iff, framed_iff] at accepted ⊢
  exact ⟨accepted.1, rfl, accepted.2⟩

def attachments (size : Nat) (decode : Octets → Option Octets) (input rawType : Octets) :=
  (ContentType.parseValue rawType).bind fun m => readBody size decode m input

/-- Rewriting a Content-Type for transmission preserves every byte of
every attachment and the unconsumed suffix. Failure is preserved too.
The same decoder and frame length are used on both sides. -/
theorem rewrite_safe (h : ContentType.rewrite rules before = some after)
    (size : Nat) (decode : Octets → Option Octets) (input : Octets) :
    attachments size decode input before = attachments size decode input after := by
  have rew := ContentType.rewrite_iff.mp h
  obtain ⟨m, source, _⟩ := rew
  obtain ⟨target, _, same⟩ := (ContentType.rewrite_iff.mp h).preserves source
  simp only [attachments, ContentType.parseValue_iff.mpr source,
    ContentType.parseValue_iff.mpr target, Option.bind_some]
  apply Option.ext
  rintro ⟨parts, rest⟩
  rw [readBody_iff, readBody_iff]
  exact ⟨fun f => f.transfer same.symm, fun f => f.transfer same⟩

private def chunks := [
  bytes "preamble\r\n--Aa:1\t\r", bytes "\nX@A:a\r\n \tb\r", bytes "\n\r\n",
  [0, 128, 13], bytes "\n--Aa:1--\r\nepilogue"]

private def wire := chunks.flatten
private def part : Part := ⟨[bytes "X@A:a", bytes " \tb"], some [0, 128]⟩

#guard parseLines .recipient mixed (chunks.foldl Splitter.feed {}).finish == some [part.spell]
#guard separate .recipient mixed wire == some [part]
#guard (separate .sender mixed wire).isNone
#guard readBody wire.length some mixed (wire ++ [99]) == some ([part], [99])
#guard (readBody 20 some mixed wire).isNone
#guard (readPartHeaders part).map (·.map Header.body) == some [bytes "a \tb"]
#guard !isToken (bytes "X@A")
#guard (readPartHeaders {part with headerLines := [bytes " stray"]}).isNone
#guard defaultType mixed part == some ⟨bytes "text", bytes "plain"⟩
#guard defaultType {mixed with subtype := bytes "Digest"} part ==
  some ⟨bytes "message", bytes "rfc822"⟩

-- Ignore preamble and epilogue at a recipient. For the unextended
-- sender grammar, check discard-text even when the padding is empty.
private def emptyPart := bytes "--Aa:1\r\n\r\n\r\n--Aa:1--"
#guard parse .sender mixed emptyPart == some [crlf]
#guard parse .recipient mixed ([255,13,10] ++ emptyPart) == some [crlf]
#guard (parse .sender mixed ([255,13,10] ++ emptyPart)).isNone
#guard parse .recipient mixed (emptyPart ++ [13,10,255]) == some [crlf]
#guard (parse .sender mixed (emptyPart ++ [13,10,255])).isNone

private def attachment : Entity :=
  ⟨[⟨bytes "X@A", bytes "a", [bytes " \tb"]⟩], some [0, 128]⟩

#guard readEntities .recipient mixed wire == some [attachment]
#guard (writeEntities mixed [attachment, ⟨[], none⟩, ⟨[], some []⟩]).bind
    (readEntities .recipient mixed) == some [attachment, ⟨[], none⟩, ⟨[], some []⟩]
#guard (writeEntities mixed [⟨[⟨bytes "X:A", [], []⟩], none⟩]).isNone
#guard (writeEntities mixed [⟨[⟨bytes "X", bytes "a\r\nY:b", []⟩], none⟩]).isNone
#guard (writeEntities mixed [⟨[⟨bytes "X", [], [bytes "Y:b"]⟩], none⟩]).isNone
#guard (writeEntities mixed [⟨[⟨bytes "--Aa", bytes "12", []⟩], none⟩]).isNone
#guard (writeEntities mixed [{attachment with payload := some (bytes "--Aa:1")}]).isNone

-- Missing or malformed boundary parameters survive syntax inspection,
-- but fail at the stricter sending and receiving APIs.
private def missing : Media := {mixed with parameters := []}
#guard ContentType.parseValue (bytes "multipart/mixed") == some missing
#guard (ContentType.insert missing {}).isNone
#guard (ContentType.choose .binary (fun _ => none)
  [⟨ContentType.name, bytes "multipart/mixed"⟩] none).isNone
#guard (ContentType.choose .examine (fun _ => some missing) [] (some wire)).isNone
#guard (ContentType.rewrite .standard (bytes "multipart/mixed;boundary=\"trailing \"")).isNone
#guard (ContentType.insert mixed {}).isSome
#guard ContentType.rewrite (fun _ _ => .ignored) (bytes "Multipart/Mixed; Boundary=\"Aa:1\"") ==
  some (bytes "multipart/mixed;boundary=\"Aa:1\"")

-- Omitted and present-but-empty payloads differ by one CRLF.
#guard Part.parse [] == some ⟨[], none⟩
#guard Part.parse [13, 10] == some ⟨[], some []⟩
#guard (compose mixed [bytes "\r\n--Aa:12"]).isNone
#guard (compose mixed [bytes "\r\n--aa:12"]).isSome
#guard (compose mixed [bytes "\r\na--Aa:1"]).isSome

end Attachments
