import Auxiliary.B3

namespace VeryFaulty.Unit.Appendix
open Finset Exact

/-- For each size, choose a single witness independent of the exponent
loss. Only the eventual size and density conditions are asymptotic. -/
theorem best (n : ℕ) :
    ∃ A : Core, A.n = n ∧ A.Exact ∧
      ∀ B : Core, B.n = n → B.Exact → Floor B.d n → Floor A.d n ∧ B.E.card ≤ A.E.card := by
  classical
  let P (k : ℕ) := ∃ B : Core, B.n = n ∧ B.Exact ∧ Floor B.d n ∧ B.E.card = k
  by_cases has : ∃ k, P k
  · obtain ⟨k,B,b,ok,f,e⟩ := has
    have le : k ≤ n^2 := by rw [← e,← b]; exact B.upper
    obtain ⟨A,v,w,r,s⟩ := Nat.findGreatest_spec (P := P) le ⟨B,b,ok,f,e⟩
    refine ⟨A,v,w,fun C c h g => ⟨r,?_⟩⟩
    rw [s]
    exact Nat.le_findGreatest (P := P) (by rw [← c]; exact C.upper) ⟨C,c,h,g,rfl⟩
  obtain ⟨sz,ok⟩ := Core.empty_spec n
  exact ⟨_,sz,ok,fun B v w r => (has ⟨_,B,v,w,r,rfl⟩).elim⟩

/-- Lemma B.3. Both terminal sets have exactly floor(sqrt n) elements
eventually. Each edge is indispensable, and the same graph family works
for every positive exponent loss 1/(10p). -/
theorem lemmaB3 :
    ∃ G : ℕ → Core,
      (∀ n, (G n).n = n ∧ (G n).Bip ∧
        Forced (G n).E (G n).X (G n).Y (G n).L ∧
        (G n).S.card = (G n).d ∧ (G n).T.card = (G n).d ∧ Disjoint (G n).S (G n).T) ∧
      ∀ p : ℕ, 0 < p → ∃ N, ∀ n ≥ N,
        Floor (G n).d n ∧ n^(11*p-1) ≤ (G n).E.card^(10*p) := by
  choose G h using best
  refine ⟨G,fun n => ⟨(h n).1,(h n).2.1.1,(h n).2.1.2,(G n).terminals⟩,?_⟩
  intro p hp
  obtain ⟨N,hn⟩ := at_loss hp
  refine ⟨N,fun n le => ?_⟩
  obtain ⟨B,v,b,f,large⟩ := hn n le
  obtain ⟨r,w⟩ := (h n).2.2 B v b f
  exact ⟨r,large.trans (Nat.pow_le_pow_left w _)⟩
end VeryFaulty.Unit.Appendix
