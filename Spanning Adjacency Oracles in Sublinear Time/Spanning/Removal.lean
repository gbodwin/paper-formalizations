import Spanning.Groups
import Spanning.Mass

/-! Printed p. 6. Updates within a single bucket. Exactly the active endpoint
blocks are removed, so the lists scanned to remove vertices are disjoint. -/
namespace Spanning.Sampling
open Finset State
variable {V : Type} [DecidableEq V] [Fintype V] {s t : State V}
  {G : Graph V} {e : V × V} {b : ℕ}

def leaving (s : State V) (b : ℕ) (e : V × V) :=
  (if s.active b e.1 then s.block e.1 else ∅) ∪
  (if s.active b e.2 then s.block e.2 else ∅)

theorem leaving_iff (x : V) :
    x ∈ leaving s b e ↔ s.active b x ∧
      (s.label x = s.label e.1 ∨ s.label x = s.label e.2) := by
  have h : ∀ y, x ∈ (if s.active b y then s.block y else ∅) ↔
      s.active b x ∧ s.label x = s.label y := by
    intro y
    by_cases eq : s.label x = s.label y
    · have a : s.active b x ↔ s.active b y := by unfold active; rw [mass_eq eq]
      by_cases v : s.active b y <;> simp [v,a,eq]
    · split <;> simp [eq]
  rw [leaving,mem_union,h,h,and_or_left]

theorem outside_block (s : State V) (e : V × V) (x : V)
    (a : s.label x ≠ s.label e.1) (c : s.label x ≠ s.label e.2) :
    (s.merge e).block x = s.block x := by
  ext y
  simp only [mem_block,merge,ite_eq_right c]
  split
  · rename_i he
    simp [he,a.symm,c.symm]
  · rfl

theorem update (he : e ∈ successes G s b) :
    vertices (s.merge e) b = vertices s b \ leaving s b e := by
  obtain ⟨_,ne,lo,_⟩ := mem_filter.mp he
  have big : 2^(b+1) ≤ (s.merge e).mass e.1 := by
    apply le_trans _ (combined ne)
    unfold smaller at lo
    rw [pow_succ]
    omega
  ext x
  simp only [vertices,mem_filter,mem_univ,true_and,mem_sdiff,leaving_iff]
  by_cases inside : s.label x = s.label e.1 ∨ s.label x = s.label e.2
  · have eq : (s.merge e).label x = (s.merge e).label e.1 := by
      rcases inside with h|h
      · exact merge_coarser _ _ h
      · simp [merge,h,ne]
    have out : ¬(s.merge e).active b x := fun act =>
      (Nat.not_lt_of_ge big) (mass_eq eq ▸ act.2)
    simp [inside,out]
  · have eq := outside_block s e x (not_or.mp inside).1 (not_or.mp inside).2
    simp [inside,active,mass,eq]

theorem subset_before (s : State V) (b : ℕ) (e : V × V) :
    leaving s b e ⊆ vertices s b := fun x h =>
  mem_filter.mpr ⟨mem_univ _,(leaving_iff x |>.mp h).1⟩

inductive Scans (G : Graph V) (b : ℕ) : State V → State V → ℕ → Prop
| done (s : State V) : Scans G b s s 0
| next {s t : State V} {e : V × V} {n : ℕ} : e ∈ successes G s b →
    Scans G b (s.merge e) t n → Scans G b s t ((leaving s b e).card+n)

theorem scan_cost {n : ℕ} (scan : Scans G b s t n) :
    n + (vertices t b).card = (vertices s b).card ∧ n ≤ Fintype.card V := by
  suffices n + (vertices t b).card = (vertices s b).card from
    ⟨this,le_trans (Nat.le_add_right n _) (this.le.trans (card_le_univ _))⟩
  induction scan with
  | done => simp
  | @next s t e n he _ ih =>
    rw [Nat.add_assoc,ih,update he,Nat.add_comm,card_sdiff_add_card_eq_card (subset_before _ _ _)]

end Spanning.Sampling
