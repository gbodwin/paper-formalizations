import OnlineReachabilityPreservers.CrestHarmonic

/-! Realize the harmonic profile with disjoint rows. This lower bound
only concerns extracting equally long prefixes from the given pieces. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crest
open Finset Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {p k : ℕ}

def parts (p : ℕ) (i : Fin p) : List (Fin (p*p)) :=
  ((List.finRange p).take (height p i)).map fun j => finProdFinEquiv (i,j)

theorem length (i : Fin p) : (parts p i).length = height p i := by
  simp [parts,min_eq_left (available i).2]

theorem simple (i : Fin p) : (parts p i).Nodup := by
  apply List.Nodup.map _ ((List.nodup_finRange p).take)
  intro x y eq
  exact congrArg Prod.snd (finProdFinEquiv.injective eq)

theorem separate {i j : Fin p} {x : Fin (p*p)}
    (l : x ∈ parts p i) (r : x ∈ parts p j) : i = j := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp l
  obtain ⟨b,_,eq⟩ := List.mem_map.mp r
  exact congrArg Prod.fst (finProdFinEquiv.injective eq.symm)

theorem full (p k : ℕ) : BridgeFree (Before (parts p)) k := by
  intro d _
  constructor
  intro u
  exact u.river_ne_arc 0 (separate u.riverStep.1 (u.arcStep 0).1)

theorem valid (p k : ℕ) : LiteralHalf k (parts p) := by
  have ne (i : Fin p) : parts p i ≠ [] := List.length_pos_iff.mp ((length i).symm ▸ (available i).1)
  refine ⟨?_,fun i => ⟨ne i,simple i⟩,(full p k).halfFree⟩
  intro i j eq
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (ne i)
  exact separate hx (eq ▸ hx)

theorem sharp (d k : ℕ) :
    let p := 2^d
    let A := parts p
    LiteralHalf k A ∧ BridgeFree (Before A) k ∧
    (∀ i, (A i).length ≤ p) ∧ p*p ≤ p*mass A ∧ mass A ≤ p*p ∧
    ∀ q, ∀ e : Fin q ↪o Fin p, ∀ h, (∀ i, h ≤ (A (e i)).length) →
      q*h ≤ p ∧ (d+2)*(q*h) ≤ 2*mass A := by
  intro p A
  have sum : mass A = ∑ i, height p i := sum_congr rfl fun i _ => length i
  have low : p ≤ mass A := by
    rw [sum]
    simpa using (sum_le_sum (s := univ) fun i _ => (show 1 ≤ height p i from (available i).1))
  refine ⟨valid _ _,full _ _,fun i => (length i).le.trans (available i).2,
    Nat.mul_le_mul_left _ low,?_,?_⟩
  · rw [sum]
    simpa using (sum_le_sum (s := univ) fun i _ => (available (p := p) i).2)
  intro q e h high
  have lim := envelope e e.injective (fun j => (high j).trans (length _).le)
  rw [sum]
  exact ⟨lim,(Nat.mul_le_mul_left _ lim).trans (harmonic d)⟩

end OnlineReachabilityPreservers.Crest
