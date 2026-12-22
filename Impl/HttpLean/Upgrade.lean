import Http.Upgrade
import HttpLean.Via

/-! RFC 9110 §7.8. Distinguish negotiation, handshake and continuation. -/
namespace Http.Upgrade

def parse (role : ListRole) (s : String) := parseList role {} Grammar.protocol s

theorem parse_iff : ps ∈ parse r s ↔ Syntax r s ps := parseList_iff

def producer (options : List String) (field : Option (List Protocol)) :=
  field.isNone || names "upgrade" options

theorem producer_iff : producer opts field ↔ Producer opts field := by
  cases field <;> simp [producer, Producer, names_iff]

def preference (rank : Protocol → Nat) (ps : List Protocol) :=
  decide (ps.Pairwise fun p q => rank q ≤ rank p)

theorem preference_iff : preference rank ps ↔ Preference rank ps := by
  simp [preference, Preference]

def invitation (version : Version) (field : Option (List Protocol)) : List Protocol :=
  if version == ⟨1,0⟩ then [] else field.getD []

theorem invitation_iff : invitation v f = ps ↔ Invitation v f ps := by
  simp [invitation, Invitation]
  split <;> grind

def offered (offers : List Protocol) (p : Protocol) := offers.any p.matchesName

theorem offered_iff : offered offers p ↔ Offered offers p := by
  simp [offered, Offered, Protocol.matchesName_iff]

def layers (depth : Protocol → Nat) (offers ps : List Protocol) :=
  !ps.isEmpty && ps.all (offered offers) &&
    decide (ps.Pairwise fun p q => depth p < depth q)

theorem layers_iff : layers depth offers ps ↔ Layers depth offers ps := by
  simp [layers, Layers, offered_iff, and_assoc]

def advertises (rank depth : Protocol → Nat) (supported : Protocol → Bool)
    (offers : List Protocol) (status : Nat) (field : Option (List Protocol)) :=
  let ps := field.getD []
  ps.all supported &&
    (if status == 101 then layers depth offers ps
    else (status != 426 || !ps.isEmpty) && preference rank ps)

theorem advertises_iff :
    advertises r d s ps code field ↔ Advertises r d s ps code field := by
  by_cases h : code = 101
  · subst code
    cases field <;> simp [advertises, Advertises, layers_iff, Layers]
  · simp [advertises, Advertises, h, preference_iff]
    grind

def switch (x : Exchange) (next : Link) (honors : Bool) (prior : List Nat) :=
  next == x.link && (x.method == "OPTIONS" || honors) &&
    (!x.expectsContinue || prior.contains 100)

theorem switch_iff : switch x n h ps ↔ Switch x n h ps := by
  simp [switch, Switch]
  grind

def resumes (x : Exchange) (method : String) (target : RequestTarget) (repeated : Bool) :=
  method == x.method && target == x.target && !repeated

theorem resumes_iff : resumes x m t r ↔ Resumes x m t r := by
  simp [resumes, Resumes, and_assoc]

def clientStart (saw : Bool) (sent total : Nat) := saw && sent == total

theorem clientStart_iff : clientStart saw sent total ↔ ClientStart saw sent total := by
  simp [clientStart, ClientStart]

end Http.Upgrade
