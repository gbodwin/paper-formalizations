import Directed.MakeLift
namespace Directed.Maker
open Finset Adaptive
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {B : ℚ} {u : V → ℚ} {a b : V}

def active (G : V → V → Prop) [DecidableRel G] (U : Finset V) (a b : V) :=
  univ.filter fun S : Finset V => S ⊆ U ∧ Can G S a b
def matrix (R : Finset (Finset V)) : V ⊕ ↥R → V → ℚ := Sum.elim
  (fun x j => if j=x then 1 else 0) (fun S j => if j ∈ S.val then -1 else 0)
def rhs (R : Finset (Finset V)) (B : ℚ) : V ⊕ ↥R → ℚ := Sum.elim (fun _ => 4*B) (fun _ => -1)
def seed (U : Finset V) (u : V → ℚ) (x : V) := if x ∈ U then u x else 0
def best (R : Finset (Finset V)) (U : Finset V) (B : ℚ) (u : V → ℚ) :=
  solve (matrix R) (rhs R B) (fun _ => -1) (seed U u) (fun _ => 0)
def single (G : V → V → Prop) [DecidableRel G] (U : Finset V) (B : ℚ) (u : V → ℚ)
    (a b : V) : V → ℚ :=
  let R := Rational.essential (active G U a b)
  let z := best R U B u
  fun x => if x ∈ U then z x else 1

theorem cond_cast (p : Prop) [Decidable p] (a b : ℚ) : ((if p then a else b : ℚ):ℝ) = if p then (a:ℝ) else b := by split <;> rfl

theorem single_spec (hu : ∀ x, 0 ≤ lift u x) (hc : ∀ x ∈ U, lift u x ≤ B)
    (hf : Far G (lift u) a b) (hb : (0:ℝ) ≤ B) :
    let z := lift (single G U B u a b)
    (∀ x, 0 ≤ z x) ∧ (∀ x ∈ U, z x ≤ 4*(B:ℝ)) ∧ Far G z a b ∧
      (∀ x ∉ U, z x = 1) ∧ ∀ t : V → ℝ, (∀ x, 0 ≤ t x) →
      (∀ x ∈ U, t x ≤ 4*(B:ℝ)) → Far G t a b → ∑ x ∈ U, z x ≤ ∑ x ∈ U, t x := by
  let R := Rational.essential (active G U a b)
  let zeroOut (t : V → ℝ) (x : V) := if x ∈ U then t x else 0
  have spec (t : V → ℝ) (ht : ∀ x, 0 ≤ t x) (hu' : ∀ x ∈ U, t x ≤ 4*(B:ℝ))
      (hf' : Far G t a b) : LP.Primal (mat (matrix R)) (lift (rhs R B)) (zeroOut t) := by
    constructor
    · intro j; unfold zeroOut; split; exact ht _; exact le_rfl
    intro i
    cases i with
    | inl x =>
      simp [mat,lift,matrix,rhs,cond_cast,ite_mul,zeroOut]
      split
      · exact hu' _ (by assumption)
      · positivity
    | inr S =>
      obtain ⟨hs,hcan⟩ := (mem_filter.mp (mem_filter.mp S.property).1).2
      have e : ∑ x ∈ S.val, zeroOut t x = ∑ x ∈ S.val, t x :=
        sum_congr rfl fun x hx => ite_eq_left (hs hx)
      simpa [mat,lift,matrix,rhs,cond_cast,ite_mul,sum_ite_mem,e] using hf' S.val hcan
  have dual : LP.Dual (mat (matrix R)) (lift (fun _ => -1)) (lift (fun _ => 0)) := by
    simp [LP.Dual,lift]
  have e : lift (seed U u) = zeroOut (lift u) := by funext x; simp [lift,seed,zeroOut,cond_cast]
  have p := spec (lift u) hu (fun x hx => by linarith [hc x hx]) hf
  rw [← e] at p
  obtain ⟨pf,g,dg,obj⟩ := lifted p dual
  let f := lift (best R U B u)
  intro z
  have on' (x) (hx : x ∈ U) : z x = f x := by simp [z,lift,single,hx,f,R]
  have off (x) (hx : x ∉ U) : z x = 1 := by simp [z,lift,single,hx]
  have hn : ∀ x, 0 ≤ z x := by
    intro x
    by_cases h : x ∈ U
    · rw [on' x h]; exact pf.1 x
    rw [off _ h]; norm_num
  refine ⟨hn,?_,?_,off,?_⟩
  · intro x hx
    rw [on' _ hx]
    simpa [mat,lift,matrix,rhs,cond_cast,ite_mul,f,best] using pf.2 (.inl x)
  · intro S hcan
    by_cases hs : S ⊆ U
    · obtain ⟨T,ht,ts⟩ := Rational.find_row (active G U a b) (mem_filter.mpr ⟨mem_univ _,hs,hcan⟩)
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg ts (fun i _ _ => hn i))
      rw [sum_congr rfl (show ∀ i ∈ T, z i = f i from fun i hi => on' _ (hs (ts hi)))]
      change 1 ≤ ∑ i ∈ T, ((best R U B u i):ℝ)
      simpa [mat,lift,matrix,rhs,cond_cast,ite_mul,sum_ite_mem,f,best] using pf.2 (.inr ⟨T,ht⟩)
    obtain ⟨x,hx,hnx⟩ := not_subset.mp hs
    exact (off x hnx).symm.le.trans (single_le_sum (fun i _ => hn i) hx)
  · intro t ht ht' hf'
    have hh := LP.weak (spec t ht ht' hf') dg
    rw [← obj] at hh
    rw [sum_congr rfl on']
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => pf.1 i)).trans ?_
    simpa [lift,zeroOut,sum_ite_mem] using hh
end Directed.Maker
