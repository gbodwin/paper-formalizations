import OnlineReachabilityPreservers.ZoneDuneSupply

/-! First choose the continuation paths. Keep every other incidence at a covered vertex, and prepare the groups only for these vertices. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Dune
open Finset
open Fork Ledger ShortFull OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}

def Ready (rows mid : Fin p → List (Fin n)) (y : Fin n)
    (S : Fin (2*L) → Finset (Fin p)) :=
  (∀ t, (S t).card = 1000) ∧ ∃ b, mid b = [] ∧
    ∀ g : Fin p → Fin 100, L ≤ (hits S g).card →
      ∃ c : Fin L ↪ Fin p, ∀ l, g (c l) = 0 ∧ Landing rows b y (c l)

attribute [-instance] Nat.decidableForallFin in
theorem first (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (rich : Rich rows 2) (H : Finset (Fin n)) (inside : ∀ i, ∀ v ∈ rows i, v ∈ H) (L : ℕ) :
    ∃ (mid : Fin p → List (Fin n)) (Y : Finset (Fin n))
      (S : Fin n → Fin (2*L) → Finset (Fin p)),
      (∀ i, (mid i).Sublist (rows i)) ∧ (∀ i, ∀ v ∈ mid i, v ∈ Y) ∧
      (∀ v ∈ Y, Ready rows mid v (S v)) ∧
      20 * (∑ i, (rows i).length) ≤ 25 * (∑ i, (mid i).length) +
        41*H.card + 25*(p*(2000*L)) := by
  classical
  let U := wideRows rows (2000*L)
  obtain ⟨f,pay⟩ := cover H (fun i => (rows i).length) (fun v => (incident rows v).card) U
  let P v := ∀ i ∈ U v, f i ≠ 0
  obtain ⟨mid,sub,idle,good,kept⟩ := crop ss H inside f (fun v => ∀ i ∈ U v, f i ≠ 0)
  let Y := H.filter fun v => ¬ P v
  have supplyY v : ∃ S : Fin (2*L) → Finset (Fin p), v ∈ Y → Ready rows mid v S := by
    by_cases hit : v ∈ Y
    · have e : ∃ b ∈ U v, f b = 0 := by
        have h := (mem_filter.mp hit).2
        unfold P at h
        push Not at h
        exact h
      obtain ⟨b,m,chosen⟩ := e
      obtain ⟨S,size,ok⟩ := supply ss free rich m
      exact ⟨S,fun _ => ⟨size,b,idle _ chosen,ok⟩⟩
    exact ⟨fun _ => ∅,fun h => (hit h).elim⟩
  choose S ready using supplyY
  refine ⟨mid,Y,S,sub,fun i v m => mem_filter.mpr
    ⟨inside i v ((sub i).subset m),good i v m⟩,ready,?_⟩
  have bound := tails ss H (2000*L)
  unfold P U at *
  have q := Nat.mul_le_mul_left 25 kept
  rw [mul_add] at q
  have full := q.trans (Nat.add_le_add_left pay _)
  omega

end OnlineReachabilityPreservers.Detour.Dune
