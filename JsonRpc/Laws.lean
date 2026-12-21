import JsonRpc.Codec

namespace JsonRpc

theorem notification_silent (c : Call) (reply : Reply (.notification c)) :
    respond (.notification c) reply = none := rfl

theorem request_correlated (id : RequestId) (c : Call) (result : Outcome) :
    respond (.request id c) result = some ⟨id, result⟩ := rfl

theorem Message.roundtrip (m : Message) : decode (encode m) = some m := by
  cases m with
  | notification c =>
    rcases c with ⟨_, _ | (_ | _)⟩ <;> rfl
  | request id c =>
    rcases c with ⟨_, _ | (_ | _)⟩ <;> cases id <;> rfl

theorem Response.roundtrip (r : Response) : decode (encode r) = some r := by
  rcases r with ⟨id, result | ⟨code, message, data⟩⟩
  · cases id <;> rfl
  · cases data <;> cases id <;> rfl

end JsonRpc
