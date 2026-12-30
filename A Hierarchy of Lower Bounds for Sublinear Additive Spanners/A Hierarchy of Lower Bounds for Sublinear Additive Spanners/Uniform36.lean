import Common36
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote
open scoped Classical
noncomputable section
namespace Uniform36
open Adaptive36
open Zero31
open Balanced
variable {V : Type} [Fintype V] {K R : ℕ}

theorem per_history (G : SimpleGraph V) (s : History V) (hk : 2 ≤ K) (hr : 4 ≤ R) :
    ∃ S : SimpleGraph V, Valid G S K R ∧ Uniform G S K R ∧ Range G S K R ∧ Strict G S (pool s 1) (pool s 2) ∧
      (S.edgeFinset.card:ℝ) ≤ C * Promote.bill (input G) K (R-4) s +
        supplement (input G) (pool s 1) (pool s 2) := by
  have empty : centers s K (K+1) = ∅ := by simp [centers]
  by_cases big : 8*R ≤ K
  · obtain ⟨D,c,t,b,f,j⟩ := stitch (input G) s hk (fun i => 4*1*R^i)
    let T : Cap (input G) (subgraph (input G) D) K R 1 2 :=
      ⟨centers s K,fun _ _ e => e.1,b,f,j,hr,rfl,empty⟩
    have g := T.longGuarantee big hk hr
    refine ⟨_,⟨g,Review36.read_fixed hk g,Wide36.capGraph T hk hr⟩,
      bundle hk hr g (by intro h;omega),cappedRange T hk,actual t,
      (Nat.cast_le.mpr ((edges _ _).trans c)).trans ?_⟩
    rw [Nat.cast_add]
    exact add_le_add (bill_bound (input G) s hk hr (Promote.weight R)
      (fun i _ => trimmed hr i)) le_rfl
  obtain ⟨D,c,t,b,f,j⟩ := stitch (input G) s hk (fun i => (R+2*1+2)^i)
  let T : Layers (input G) (subgraph (input G) D) K R 1 2 :=
    ⟨centers s K,fun _ _ e => e.1,b,f,j,empty⟩
  have strong (L : ℕ) : Join (input G) (subgraph (input G) D) (centers s K 1)
      (centers s K 2) L 2 0 := by
    simpa only [centers,show 1 ≤ K by omega,hk,↓reduceIte] using t.join L
  let F : Free (input G) (subgraph (input G) D) K R := ⟨T,strong⟩
  have g := T.longGuarantee hk hr
  refine ⟨_,⟨g,Review36.read_fixed hk g,Wide36.graph T hk hr⟩,
    bundle hk hr g (fun h => F.metric hk h),ordinaryRange T hk hr,actual t,
    (Nat.cast_le.mpr ((edges _ _).trans c)).trans ?_⟩
  rw [Nat.cast_add]
  exact add_le_add (bill_bound (input G) s hk hr (factor R)
    (fun i hi => inflated hr (by omega))) le_rfl

/-- The uniform integer stretch works on the strict construction at the original schedule. -/
theorem full (G : SimpleGraph V) (hn : 0 < Fintype.card V) (hk : 2 ≤ K) (hr : 4 ≤ R) :
    let n := Fintype.card V
    ∃ S : History V → SimpleGraph V,
      (∀ s, Valid G (S s) K R ∧ Uniform G (S s) K R ∧ Range G (S s) K R ∧ Strict G (S s) (pool s 1) (pool s 2)) ∧
      chain (p n K R) K (fun s => ((S s).edgeFinset.card:ℝ)) ≤
        (6*C*K+2) * Z n K R := by
  intro n
  choose S v u r t c using fun s => Uniform36.per_history G s hk hr
  refine ⟨S,fun s => ⟨v s,u s,r s,t s⟩,?_⟩
  refine (Promote.compare _ (rate_ok hn (by unfold sizeTerm;positivity) _) _ c).trans ?_
  rw [linear _ _ (fun s => C * (Promote.bill (input G) K (R-4) s:ℝ))
    (fun s => (supplement (input G) (pool s 1) (pool s 2):ℝ)),add_mul]
  apply add_le_add _ (extra_cost (input G) hn hk hr)
  refine (bounded (input G) hn hk hr _ (fun _ => le_rfl)).trans ?_
  have a : (n:ℝ) ≤ Z n K R := by rw [← size_eq hr];exact lower hn _ _
  have b : 2 ≤ (K:ℝ) := by exact_mod_cast hk
  have z : 0 ≤ Z n K R := le_trans (by positivity) a
  rw [show 6*C*(K:ℝ)*Z n K R = C*(6*K*Z n K R) by ring]
  apply mul_le_mul_of_nonneg_left _ (by linarith [four])
  linarith only [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (K:ℝ)+2),
    mul_le_mul_of_nonneg_right b z]
end Uniform36
end
