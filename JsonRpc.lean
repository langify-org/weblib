import JsonRpc.FromText
import JsonRpc.Server.Laws
import JsonRpc.Server.Extensions

/-!
# JSON-RPC 2.0

`JsonRpc.Protocol.Exchange` relates parsed input to allowed replies for a
given method contract. `JsonRpc.Compliant` lifts it to a whole server.
`JsonRpc.Compliant.silent` characterizes silence independently of scheduling.
The optional sequential implementation is in `JsonRpcLean`.
-/
