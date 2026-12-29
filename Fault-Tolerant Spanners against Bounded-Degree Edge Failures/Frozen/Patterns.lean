prelude
import ClusterStage
namespace Sharp
open JointCover LocalGraph TraceBound
variable {n r b : Nat} {l : List (E n)}

def clean (l : List (E n)) := ∀ e ∈ l, e.1 ≠ e.2
def live (l : List (E n)) := ∀ e ∈ l, freq e l ≠ 1

theorem survives (hb : 0 < b) (hc : clean l) (ha : avg b l ≠ 0) : live l := by
  intro e he eq
  have h := identity hb (hc _ he) l
  rw [eq,factor,show ((b : Int)-1)^1 + ((b : Int)-1)*(-1)^1 = 0 by grind,Int.zero_mul] at h
  exact Int.mul_ne_zero ha (by omega) h

theorem three {k : Nat} (hp : 1 ≤ k) :
    0 ≤ factor 3 k ∧ (k ≠ 1 → 3 ≤ factor 3 k) := by
  have h : ((-1 : Int)^k).natAbs = 1 := by rw [Int.natAbs_pow];simp
  have e : factor 3 k = ↑(2^k : Nat) + 2*(-1)^k := by rw [factor,Int.natCast_pow];rfl
  by_cases hk : k = 1
  · subst k; decide
  by_cases hl : k = 2
  · subst k; decide
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k)
  omega

theorem remove_live {e : E n} (h : live l) : live (dropEdge e l) := by
  intro a ha
  obtain ⟨hm,he⟩ := List.mem_filter.mp ha
  have ne := of_decide_eq_true he
  have eq : freq a (dropEdge e l) = freq a l := by
    rw [freq,dropEdge,Moving.portion]
    apply Host.list_congr
    intro z _
    by_cases hz : z = e
    · simp [hz,hit,Ne.symm ne]
    · simp [hz]
  rw [eq];exact h _ hm

theorem dense_aux (k : Nat) (hl : l.length ≤ k) (hc : clean l) :
    0 ≤ avg 3 l ∧ (live l → ((samples n 3).length : Int) ≤ avg 3 l) := by
  induction k generalizing l with
  | zero =>
    have := List.eq_nil_of_length_eq_zero (by omega : l.length = 0)
    subst l; simp [avg,prod,const]
  | succ k ih =>
    by_cases hz : l = []
    · subst l;simp [avg,prod,const]
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hz
    have hp : 1 ≤ freq a l := by simpa [hit,freq] using summand ha (hit a)
    have hlen := (separate (b:=3) a l (fun _ => false)).2
    obtain ⟨hn,hm⟩ := ih (l := dropEdge a l) (by omega)
      (fun _ he => hc _ (List.mem_filter.mp he).1)
    have h := identity (by decide : 0 < 3) (hc a ha) l
    have h₁ := Int.mul_nonneg (three hp).1 hn
    constructor
    · omega
    · intro hv
      have := Int.mul_le_mul_of_nonneg_right ((three hp).2 (hv a ha)) hn
      have := hm (remove_live hv)
      omega

theorem dense (hc : clean l) : 0 ≤ avg 3 l := (dense_aux _ (Nat.le_refl _) hc).1
theorem full (hc : clean l) (hv : live l) :
    (samples n 3).length ≤ (avg 3 l).natAbs := by
  have := (dense_aux _ (Nat.le_refl _) hc).2 hv
  omega
end Sharp
