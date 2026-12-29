import VFTEmulators.MinPolicy
namespace VFTEmulators.Online.Min
open Finset Node Job
noncomputable section
variable {m d A : ℕ}

theorem valid (c : Tape m d) : (plan m).Legal (trace c) c 2 := by
  refine ⟨well m,fun r => ?_⟩
  rw [same]
  exact ⟨force_min r,((legal c).2 r).2⟩

def executes (c : Tape m d) :=
  (plan m).Legal (trace c) c 2 ∧
  (∀ r, (plan m).run c 2 prefer (time r) = (priorEdges c r,H c r)) ∧
  (∀ r, take c r → ∀ F, demand c r F → first (prefer r) F)

theorem fixed_minimum (c : Tape m d) : executes c := by
  refine ⟨valid c,?_,fun _ _ _ bad => first_forcing bad⟩
  intro r
  have h := (plan m).run_eq (trace c) c 2 (valid c) (time r)
  exact h.trans (Prod.ext rfl (same c r))

open scoped Classical in
def goodTapes (m d A : ℕ) :=
  univ.filter fun c : Tape m d => (plan m).Good (trace c) A

theorem sub : goodTapes m d A ⊆ obey m d A := by
  classical
  intro c hc
  exact mem_filter.mpr ⟨mem_univ _,fun r tk => (mass_le c r).trans ((mem_filter.mp hc).2 r tk)⟩

theorem finite_tail {q : ℕ} (hq : 2 ≤ q) :
    let m := branches q
    let n := Fintype.card (Node m)
    let d := 2*q
    n = 4*q^3 ∧ d^3 = 2*n ∧
    (∀ c : Tape m d, executes c) ∧
    d^2 * (goodTapes m d (q^3)).card ≤ 2 * Fintype.card (Tape m d) := by
  obtain ⟨sz,d,_,tail⟩ := lemma_2_3_failure hq
  exact ⟨sz,d,fixed_minimum,(Nat.mul_le_mul_left _ (card_le_card sub)).trans tail⟩

theorem minimum_failure (C L M : ℕ) :
    ∃ q : ℕ, 2 ≤ q ∧ M ≤ q ∧
      let m := branches q
      let n := Fintype.card (Node m)
      let d := 2*q
      n = 4*q^3 ∧ d^3 = 2*n ∧
      (∀ c : Tape m d, executes c) ∧
      (M+1) * (goodTapes m d (C*(Nat.clog 2 n)^L * 2 * d^2)).card <
        Fintype.card (Tape m d) := by
  obtain ⟨q,size,big,sz,d,_,tail⟩ := no_polylog_tail C L M
  exact ⟨q,size,big,sz,d,fixed_minimum,(Nat.mul_le_mul_left _ (card_le_card sub)).trans_lt tail⟩

end
end VFTEmulators.Online.Min
