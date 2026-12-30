import Sparse36
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote Finset
open scoped Classical
noncomputable section
namespace Independent13
variable {V : Type} {q r t : ℝ}

/-- Adding the independent second sample to the first converts the joint law
into promotion. The eligibility test itself still uses only the second sample. -/
theorem coupling (ht : t = q+r-q*r) (hp : 0 < t)
    (T : Finset V) (f : Finset V → Finset V → ℝ) :
    avg T q (fun A => avg T r (fun B => f (A ∪ B) B)) =
      avg T t (fun C => avg C (r/t) (f C)) := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp [avg,mass]
  | @insert x T hx ih =>
    have expand (g : Finset V → Finset V → ℝ) :
        avg T t (fun A => avg (insert x A) (r/t) (g A)) =
        (1-r/t)*avg T t (fun A => avg A (r/t) (g A)) +
        (r/t)*avg T t (fun A => avg A (r/t) (fun B => g A (insert x B))) := by
      rw [← Promote.scale,← Promote.scale,← Promote.add]
      apply sum_congr rfl
      intro A hA
      dsimp only
      rw [Promote.step (show x ∉ A from fun e => hx (mem_powerset.mp hA e))]
    rw [Promote.step hx,Promote.step hx t]
    simp only [Promote.step hx r,insert_union,union_insert,insert_idem,
      Promote.add,Promote.scale]
    rw [expand (fun A B => f (insert x A) B),ih f,
      ih (fun A B => f (insert x A) (insert x B)),ih (fun A B => f (insert x A) B)]
    field_simp
    rw [ht]
    ring

theorem combined (hq : 0 < q) (hq' : q ≤ 1) (hr : 0 < r) (hr' : r < q)
    (ht : t = q+r-q*r) :
    0 < t ∧ t ≤ 1 ∧ r < t ∧ q ≤ t ∧ t ≤ 2*q := by
  have a : r < 1 := hr'.trans_le hq'
  have e : q ≤ t := by linarith only [ht,mul_le_of_le_one_left hr.le hq']
  exact ⟨hq.trans_le e,by nlinarith,hr'.trans_le e,e,by nlinarith⟩

variable [Fintype V]
def law (q r : ℝ) (f : Finset V → Finset V → ℝ) :=
  avg univ q (fun A => avg univ r (f A))

theorem strict (G : Graph V) (hq : 0 < q) (hq' : q ≤ 1) (hr : 0 < r) (hr' : r < q)
    (cube : r ≤ q^3) :
    ∃ P : Finset V → Finset V → Edges V,
      (∀ A B, (∀ e ∈ P A B, G.adj e.1 e.2) ∧ ∀ D : Edges V,
        Zero31.Covers G A B (D ∪ P A B)) ∧
      law q r (fun A B => ((P A B).card:ℝ)) ≤ 32*((Fintype.card V:ℝ)*q^2/r) := by
  let t := q+r-q*r
  obtain ⟨hp,hu,hv,hl,hw⟩ := combined hq hq' hr hr' (rfl : t = _)
  obtain ⟨P,ok,c⟩ := Zero31.theorem_3_1 G hp hu hr hv
    (cube.trans (pow_le_pow_left₀ hq.le hl 3))
  refine ⟨fun A B => P (A ∪ B) B,fun A B => ⟨(ok _ _).1,?_⟩,?_⟩
  · intro D x a y b
    exact (ok _ _).2 D x (mem_union_left _ a) y (mem_union_left _ b)
  unfold law
  rw [coupling (rfl : t = _) hp univ (fun A B => ((P A B).card:ℝ))]
  apply c.trans
  calc
    _ ≤ 8*((Fintype.card V:ℝ)*(2*q)^2/r) := by gcongr
    _ = _ := by ring
end Independent13
end
