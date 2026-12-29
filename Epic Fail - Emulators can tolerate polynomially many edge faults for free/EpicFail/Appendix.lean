import EpicFail.Cut

namespace EpicFail.Appendix

/-- For one edge, the average degree is 2/n. Writing the two comparison
constants as 1/L and U gives the inequalities below after clearing denominators. -/
def Comparable (n L U d : ℕ) := 2 ≤ L*n*d ∧ n*d ≤ U*2

theorem no_degree {n U L d : ℕ} (h : 2*U < n) : ¬ Comparable n L U d := by
  rintro ⟨lower,upper⟩
  have pos : 0 < d := Nat.pos_of_ne_zero (fun eq => by simp [eq] at lower)
  have := Nat.le_mul_of_pos_right n pos
  omega

/-- No graph with a vertex can obey the asserted uniform comparison in
the one-edge family. This concerns the unqualified statement of Lemma A.1. -/
theorem sparse_counterexample (L U k : ℕ) :
    ∃ (n : ℕ) (E : Edges (Fin n)), 2 ≤ n ∧ E.card = 1 ∧
      (∀ x, s(x,x) ∉ E) ∧ Double E (fun _ => 0) k ∅ ∧
      ∀ (V : Type) [Nonempty V] (degree : V → ℕ), ¬ ∀ x, Comparable n L U (degree x) := by
  let n := 2*U + 2
  let x : Fin n := ⟨0,by unfold n; omega⟩
  let y : Fin n := ⟨1,by unfold n; omega⟩
  let E : Edges (Fin n) := {s(x,y)}
  have size : E.card = 1 := Finset.card_singleton _
  refine ⟨n,E,by unfold n; omega,size,?_,?_,?_⟩
  · intro a ha
    have eq := Finset.mem_singleton.mp ha
    have ne : x ≠ y := by intro h; have := congrArg Fin.val h; simp [x,y] at this
    rcases Sym2.eq_iff.mp eq with ⟨h,g⟩|⟨h,g⟩
    · exact ne (h.symm.trans g)
    · exact ne (g.symm.trans h)
  · refine ⟨by simp,?_⟩
    intro C hs hc
    have := hc.min_size.trans (Finset.card_le_card hs)
    omega
  · intro V hv degree h
    obtain ⟨v⟩ := hv
    exact no_degree (by unfold n; omega : 2*U < n) (h v)

end EpicFail.Appendix
