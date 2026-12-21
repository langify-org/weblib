import JsonPointer.Derived
import Abnf.Decision
import HtmlLean
import JsonSchema.Formats
import Uri
import JsonPointer
import JsonTextLean
import JsonSchema.FromText
import Greeting
import JsonRpcLean
import JsonSchemaLean
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open JsonRpc
open JsonSchema.Draft202012

-- Resolve names against the compiled environment. A definition alone cannot
-- serve as a proof. New registry theorems join the same transitive audit below.
private def claimTheorems : Lean.Elab.Command.CommandElabM (List Lean.Name) := do
  let dir : System.FilePath := "docs/standards/claims"
  let mut proofs := []
  for entry in ← dir.readDir do
    if entry.path.extension != some "json" then continue
    let json ← Lean.ofExcept <| Lean.Json.parse (← IO.FS.readFile entry.path)
    for claim in ← Lean.ofExcept json.getArr? do
      let id ← Lean.ofExcept <| claim.getObjValAs? String "id"
      for field in ["definitions", "implementations", "theorems"] do
        for name in ← Lean.ofExcept <| claim.getObjValAs? (List String) field do
          let info ← Lean.getConstInfo name.toName
          if field == "theorems" then
            unless info.isTheorem do throwError "{id}: {name} is not a theorem"
            proofs := info.name :: proofs
          else
            unless info.isDefinition do throwError "{id}: {name} is not a definition"
  return proofs

-- Audit the compiled declarations, including transitive proof dependencies.
run_cmd do
  for decl in [``Abnf.codec, ``Abnf.Codec.parse_iff, ``Abnf.Codec.render_iff,
      ``Abnf.Codec.render_parse, ``Abnf.Codec.parse_render, ``JsonPointer.Derived.agree,
      ``Abnf.check_iff, ``Abnf.derives_iff, ``Abnf.reject, ``Abnf.Derives.star_range_iff, ``Abnf.Matches.star_iff,
      ``JsonPointer.decodeFragment_iff, ``JsonPointer.fragment_roundtrip, ``JsonPointer.fragment_injective,
      ``JsonPointer.decode_iff, ``JsonPointer.isPointer_iff, ``JsonPointer.syntax_iff, ``JsonPointer.roundtrip, ``JsonPointer.encode_injective,
      ``JsonPointer.arrayIndex_iff, ``JsonPointer.Selects.unique, ``JsonPointer.selects_append_iff,
      ``Abnf.excludes_sound, ``Uri.Absolute.no_hash, ``Uri.Fragment.reference,
      ``Uri.isFragment_iff, ``Uri.Percent.valid_fragment, ``Uri.Resolves.fragment,
      ``Uri.isUri_iff, ``Uri.isAbsolute_iff, ``Uri.isReference_iff, ``Uri.render_split,
      ``Uri.Path.normal, ``Uri.Path.idempotent, ``Uri.resolve_iff, ``Uri.Resolves.unique,
      ``Uri.Percent.decode_iff, ``Uri.Percent.roundtrip, ``Uri.Percent.invalid,
      ``Utf8.character, ``Utf8.valid_iff_encodes, ``Utf8.validate_iff, ``Utf8.invalid_iff,
      ``JsonText.Wire.valid, ``JsonText.wire_iff, ``JsonText.Text.unique, ``JsonText.Units.decode_iff,
      ``JsonText.Wire.unique, ``JsonText.WithBOM.disjoint, ``JsonText.WithBOM.unique,
      ``JsonText.representable, ``JsonText.encoder_exists,
      ``JsonSchema.number_instance_iff, ``JsonRpc.number_denotes,
      ``JsonText.Model.same_domain, ``JsonRpc.decimal_exact, ``Protocol.readInput_iff,
      ``Protocol.TextExchange.silent, ``Protocol.TextExchange.parse_error,
      ``Protocol.TextExchange.correlated, ``Compliant.textExchange,
      ``JsonText.ExactParser.roundtrip, ``JsonText.ExactParser.agree,
      ``JsonText.parse_exact, ``JsonText.parseBytes_iff, ``JsonText.parseBytes_invalid,
      ``Spec.request_unique, ``Spec.response_unique,
      ``Compliant.correlated, ``Compliant.silent, ``Compliant.weaken,
      ``Protocol.Exchange.change_extensions, ``Protocol.Batch.ids,
      ``Request.roundtrip, ``Response.roundtrip, ``Semantics.Batch.calls,
      ``Semantics.Batch.ids, ``Server.compliant, ``serveIO_correct, ``serveIO_conforms,
      ``StringFormat.implements, ``resolveAddress_iff, ``static_target_iff, ``static_pointer, ``Describes.unique, ``static_target, ``outermost, ``JsonSchema.Draft202012.Outcome.covered_iff,
      ``JsonSchema.Draft202012.Outcome.failed_branch, ``Plan.stable, ``run_stable,
      ``Applies.iff_evaluate, ``evaluates_iff, ``Judgment.unique,
      ``Judgment.invalid, ``judgment_iff, ``Normalizes.correct,
      ``Flag.positive, ``Flag.negative,
      ``JsonSchema.instance_iff, ``JsonSchema.InstanceOf.unique,
      ``JsonSchema.InstanceOf.equivalent_iff, ``JsonSchema.acceptsText_iff,
      ``JsonSchema.Value.equivalent_of_perm, ``JsonSchema.Value.equivalent_iff,
      ``JsonSchema.Conforms.agree, ``JsonSchema.Schema.validate_conforms,
      ``JsonSchema.Schema.validate_iff, ``JsonSchema.Schema.validate_congr,
      ``JsonSchema.Schema.check_iff, ``JsonSchema.Schema.Valid.lookup_field,
      ``Greeting.hasName] ++ (← claimTheorems) do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
