import JsonRpcDecide.Codec.Correctness

namespace JsonRpc

theorem Error.roundtrip (e : Error) : decode (encode e) = some e :=
  (decode_correct _ _).mpr (encode_correct e)

theorem Request.roundtrip (m : Request) : decode (encode m) = some m :=
  (decode_correct _ _).mpr (encode_correct m)

theorem Response.roundtrip (r : Response) : decode (encode r) = some r :=
  (decode_correct _ _).mpr (encode_correct r)

end JsonRpc
