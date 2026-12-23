import JsonRpc.FromText
import JsonTextDecide
import JsonRpcDecide.Codec.Laws

namespace JsonRpc.Protocol

def decideInput (s : String) : Option (Option Lean.Json) :=
  readInput JsonText.parse s

theorem decideInput_iff {s : String} {input : Option Lean.Json} :
    decideInput s = some input ↔ Input s input :=
  readInput_iff JsonText.parse_exact

end JsonRpc.Protocol
