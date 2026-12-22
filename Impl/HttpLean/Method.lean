import Http.Method
import HttpLean.ContentLocation

/-! RFC 9110 §§3.1, 9.1–2, 9.3.1–5. Method classification, intended
effects and independent retry and caching constraints. -/
namespace Http.Method

def all : List Purpose := [.retrieve,.metadata,.process,.replace,.remove,.tunnel,.options,.reflect]

theorem member (p : Purpose) : p ∈ all := by cases p <;> decide +kernel

theorem Purpose.name_injective (a b : Purpose) (h : a.name = b.name) : a = b := by
  cases a <;> cases b <;> revert h <;> decide +kernel

def standard (s : String) := all.find? (fun p => p.name == s)

theorem standard_iff : standard s = some p ↔ Standard s p := by
  constructor
  · intro h
    unfold standard at h
    have ok := List.find?_some h
    exact (beq_iff_eq.mp ok).symm
  · rintro rfl
    cases p <;> decide +kernel

def generalPurpose (vs : List String) := vs.contains "GET" && vs.contains "HEAD"

theorem generalPurpose_iff : generalPurpose vs ↔ GeneralPurpose vs := by
  simp [generalPurpose, GeneralPurpose]

def registered (registry : List String) (name : String) := registry.contains name

theorem registered_iff : registered r n ↔ Registered r n := by simp [registered, Registered]

def specializes (allows : α → Bool) (possible : List α) := possible.all allows

theorem specializes_iff : specializes f xs ↔ Specializes (fun a => f a) xs := by
  simp [specializes, Specializes]

def access (known implemented allowed : List String) (name : String) : Support :=
  if !known.contains name then .unknown
  else if !implemented.contains name then .unavailable
  else if allowed.contains name then .permitted else .forbidden

theorem access_iff : access k i a n = s ↔ Access k i a n s := by
  cases s <;> simp [access, Access] <;> grind

def suggested : Support → Option Nat
  | .unknown | .unavailable => some 501
  | .forbidden => some 405
  | .permitted => none

theorem suggested_iff : suggested s = code ↔ Suggested s code := by
  cases s <;> simp [suggested, Suggested, eq_comm]

def safe (p : Purpose) := [Purpose.retrieve,.metadata,.options,.reflect].contains p

theorem safe_iff : safe p ↔ Safe p := by simp [safe, Safe]

def idempotent (p : Purpose) := safe p || p == .replace || p == .remove

theorem idempotent_iff : idempotent p ↔ Idempotent p := by
  simp [idempotent, Idempotent, safe_iff, or_assoc]

def effect (p : Purpose) (desired : α) (process : α → Option α → Option α) : Option α → Option α :=
  match p with
  | .replace => fun _ => some desired
  | .remove => fun _ => none
  | .process => process desired
  | _ => id

theorem effect_iff : effect p d f s = t ↔ Effect p d f s t := by
  cases p <;> simp [effect, Effect, eq_comm]

theorem read_only (h : Safe p) : ReadOnly (effect p d f) :=
  fun _ => Effect.safe h (effect_iff.mp rfl)

theorem stable (h : Idempotent p) : Stable (effect p d f) :=
  fun _ => Effect.idempotent h (effect_iff.mp rfl) (effect_iff.mp rfl)

theorem repeated (h : Idempotent p) (f : α → Option α → Option α) (d : α) (s : Option α) (n : Nat) :
    repeatEffect (effect p d f) (n+1) s = effect p d f s :=
  (stable h).repeat s n

def actionAllowed (safe unsafeAction enabled : Bool) := !(safe && unsafeAction && enabled)

theorem actionAllowed_iff : actionAllowed s a e ↔ ActionAllowed s a e := by
  simp [actionAllowed, ActionAllowed]
  grind

def presentation (safe presented distinguishes warned : Bool) :=
  !presented || (distinguishes && (safe || warned))

theorem presentation_iff : presentation s p d w ↔ Presentation s p d w := by
  simp [presentation, Presentation]
  grind

def Retry.permitted (x : Retry) := !x.proxy || x.methodIdempotent || x.requestIdempotent

theorem Retry.permitted_iff : Retry.permitted x ↔ Retry.Permitted x := by
  simp [permitted, Permitted]
  grind

def Retry.advisable (x : Retry) :=
  !x.failedRetry && (x.methodIdempotent || x.requestIdempotent || x.notApplied)

theorem Retry.advisable_iff : Retry.advisable x ↔ Retry.Advisable x := by
  simp [advisable, Advisable, or_assoc]

def Retry.automatic (x : Retry) (failed read : Bool) :=
  failed && !read && x.permitted && x.advisable

theorem Retry.automatic_iff : Retry.automatic x f r ↔ Retry.Automatic x f r := by
  simp [automatic, Automatic, permitted_iff, advisable_iff, and_assoc]

def cacheable (p : Purpose) := [Purpose.retrieve,.metadata,.process].contains p

theorem cacheable_iff : cacheable p ↔ Cacheable p := by simp [cacheable, Cacheable]

def Cache.store (c : Cache) (p : Purpose) :=
  c.enabled && c.storageRules && cacheable p &&
    (p != .process || (c.explicitFreshness && c.contentLocation == some c.target))

theorem Cache.store_iff : Cache.store c p ↔ Cache.Store c p := by
  simp [store, Store, cacheable_iff]
  grind

def Cache.reuse (c : Cache) (p : Purpose) (method : String) (uri : Uri.Components) :=
  c.store p && c.reuseRules && uri == c.target &&
    (method == "HEAD" || (method == "GET" && p != .metadata))

theorem Cache.reuse_iff : Cache.reuse c p m u ↔ Cache.Reuse c p m u := by
  simp [reuse, Reuse, store_iff, and_assoc]

def invalidates (p : Purpose) (status : Nat) (target key : Uri.Components) :=
  (p == .replace || p == .remove) && successful status && target == key

theorem invalidates_iff : invalidates p s t k ↔ Invalidates p s t k := by
  simp [invalidates, Invalidates, successful_iff, and_assoc]

def extensionCache (allows details : Bool) := allows && details

theorem extensionCache_iff : extensionCache a d ↔ ExtensionCache a d := by
  simp [extensionCache, ExtensionCache]

end Http.Method
