import LightEFTSpanners.CorrectedPackingLevels

/-! Raising increases the sum of all heights. Inserting or exchanging
increases the sum of one plus the height over the assigned edges.
Together these give a polynomial bound on the number of steps. -/
namespace LightEFTSpanners.Pack
open Finset
variable {V E : Type*} {k : ℕ}

def score (l : E → ℕ) (T : Finset E) := ∑ e ∈ T, (l e + 1)
def potential (D : Finset E) (p : Paint E k) :=
  (∑ e ∈ D, p.level e) + ∑ i, score p.level (p.tree i)
def limit (m k : ℕ) := m*(m+1) + k*(m*(m+2))

variable [DecidableEq E] {G : Net V E} {D T U : Finset E} {p : Paint E k}
  {i : Fin k} {e f : E}

theorem Sound.le_limit (h : Sound G D p) : potential D p ≤ limit D.card k := by
  have ha : ∑ e ∈ D, p.level e ≤ ∑ _e ∈ D, (D.card+1) := sum_le_sum h.bound
  have hb (i : Fin k) : score p.level (p.tree i) ≤ D.card*(D.card+2) := by
    have ht : score p.level (p.tree i) ≤ ∑ _e ∈ p.tree i, (D.card+2) :=
      sum_le_sum fun e he => Nat.succ_le_succ (h.bound e (h.sub i he))
    rw [sum_const,smul_eq_mul] at ht
    exact ht.trans (Nat.mul_le_mul_right _ (card_le_card (h.sub i)))
  have hsum : ∑ i, score p.level (p.tree i) ≤ ∑ _i : Fin k, D.card*(D.card+2) :=
    sum_le_sum fun i _ => hb i
  simpa only [potential,limit,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
    using Nat.add_le_add ha hsum

theorem potential_raise (he : e ∈ D) (p : Paint E k) :
    potential D p < potential D (raise p e) := by
  have hm (f : E) : p.level f ≤ (raise p e).level f := by
    by_cases hf : f = e <;> simp [raise,hf]
  refine Nat.add_lt_add_of_lt_of_le (sum_lt_sum (fun f _ => hm f)
    ⟨e,he,by simp [raise]⟩) ?_
  exact sum_le_sum fun i _ => sum_le_sum fun f _ => Nat.add_le_add_right (hm f) _

omit [DecidableEq E] in
theorem potential_load (D : Finset E) (h : score p.level (p.tree i) < score p.level U) :
    potential D p < potential D (load p i U) := by
  unfold potential
  apply Nat.add_lt_add_left
  refine sum_lt_sum ?_ ⟨i,mem_univ _,by simpa [load] using h⟩
  intro j _
  by_cases hj : j = i
  · simpa [load,hj] using h.le
  · simp [load,hj]

theorem potential_put (D : Finset E) (hf : Free p e) (i : Fin k) :
    potential D p < potential D (load p i (insert e (p.tree i))) := by
  apply potential_load
  unfold score
  rw [sum_insert (hf i)]
  omega

theorem potential_swap (D : Finset E) (hf : Free p e) (hm : f ∈ p.tree i)
    (hl : p.level f < p.level e) :
    potential D p < potential D (load p i (insert e ((p.tree i).erase f))) := by
  apply potential_load
  unfold score
  rw [sum_insert (show e ∉ (p.tree i).erase f from fun h => hf i (mem_of_mem_erase h))]
  have h := add_sum_erase (p.tree i) (fun g => p.level g + 1) hm
  omega

end LightEFTSpanners.Pack
