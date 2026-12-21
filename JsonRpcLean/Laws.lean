import JsonRpcLean.Correctness

namespace JsonRpc

theorem notification_silent (c : Call) (reply : Reply (.notification c)) :
    respond (.notification c) reply = none := rfl

theorem request_correlated (id : RequestId) (c : Call) (result : Outcome) :
    respond (.request id c) result = some ⟨id, result⟩ := rfl

theorem Error.roundtrip (e : Error) : decode (encode e) = some e :=
  (decode_correct _ _).mpr (encode_correct e)

theorem Message.roundtrip (m : Message) : decode (encode m) = some m :=
  (decode_correct _ _).mpr (encode_correct m)

theorem Response.roundtrip (r : Response) : decode (encode r) = some r :=
  (decode_correct _ _).mpr (encode_correct r)

end JsonRpc
