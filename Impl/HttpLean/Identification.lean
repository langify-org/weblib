import Http.Identification
import HttpLean.Via

/-! RFC 9110 §§10.1.2, 10.1.5, 10.2.4. Mailbox recognition, product
lists, producer checks and privacy recommendations. -/
namespace Http

namespace From

def mailbox (obsolete : Bool) (s : String) :=
  newFieldValue s && Grammar.accepts (Grammar.mailbox obsolete) s

theorem mailbox_iff : mailbox old s ↔ Mailbox old s := by
  simp [mailbox, Mailbox, newFieldValue_iff, Grammar.accepts_iff]
  exact fun _ => ⟨fun ⟨(),h⟩ => h,fun h => ⟨(),h⟩⟩

def valid (s : String) := mailbox true s

theorem valid_iff : valid s ↔ Syntax s := mailbox_iff

def userConsent (configured : Bool) (field : Option String) := configured || field.isNone

theorem userConsent_iff : userConsent c f ↔ UserConsent c f := by
  cases f <;> simp [userConsent, UserConsent]

def contact (robot : Bool) (controlled : String → Bool) (field : Option String) :=
  !robot || field.any fun a => mailbox false a && controlled a

theorem contact_iff : contact r c f ↔ Contact r c f := by
  cases r <;> cases f <;> simp [contact, Contact, mailbox_iff]

def serverAdvice (access auth : Bool) := !(access || auth)

theorem serverAdvice_iff : serverAdvice ac auth ↔ ServerAdvice ac auth := by
  simp [serverAdvice, ServerAdvice]

end From

namespace Software

def parse (s : String) := Grammar.parse Grammar.software s

theorem parse_iff : info ∈ parse s ↔ Syntax s info := Grammar.parse_iff

def ordered (rank : Product → Nat) (s : Software) :=
  decide (s.products.Pairwise fun a b => rank b ≤ rank a)

theorem ordered_iff : ordered rank s ↔ Ordered rank s := by simp [ordered, Ordered]

def includes (sender : Sender) (disabled : Bool) (field : Option Software) :=
  sender == .server || disabled || field.isSome

theorem includes_iff : includes sender d f ↔ Includes sender d f := by
  cases sender <;> cases d <;> simp [includes, Includes]

def producer (essential : Product → Bool) (info : Software) :=
  info.products.all essential

theorem producer_iff : producer e i ↔ Producer e i := by simp [producer, Producer]

def userAdvice (versionOnly : String → Bool) (own : Product → Bool) (info : Software) :=
  info.products.all fun p => own p && p.version.all versionOnly

theorem userAdvice_iff : userAdvice v o i ↔ UserAdvice v o i := by
  simp [userAdvice, UserAdvice, Option.all_eq_true]

def detail (coarse thirdParty : Product → Bool) (limit : Nat) (info : Software) :=
  info.products.all coarse && info.products.countP thirdParty ≤ limit

theorem detail_iff : detail c t n i ↔ Detail c t n i := by
  simp [detail, Detail]

end Software
end Http
