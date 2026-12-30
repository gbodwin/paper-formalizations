import Law31
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote
open scoped Classical
noncomputable section
namespace Zero31
open Balanced
variable {V : Type} [Fintype V] {K R : ℕ}

def Strict (G S : SimpleGraph V) (A B : Finset V) :=
  ∀ x ∈ A, ∀ y ∈ A, G.Reachable x y →
    (∀ z ∈ B, G.Reachable x z → G.dist x y < G.dist x z) →
    S.Reachable x y ∧ S.dist x y ≤ G.dist x y + 2

omit [Fintype V] in
theorem actual {G : SimpleGraph V} {A B : Finset V} {D : Edges V}
    (h : Covers (input G) A B D) :
    Strict G (subgraph (input G) D).simple A B := by
  intro x a y b xy far
  have w := ((shortest_iff (G := input G)).mpr ⟨xy,rfl⟩).1
  have d : ¬ Access (input G) B (G.dist x y) x := by
    rintro ⟨z,hz,m,p,l⟩
    obtain ⟨v,hv⟩ := toMathlib (G := G) p
    exact (far z hz ⟨v⟩).not_ge ((SimpleGraph.dist_le v).trans (hv.trans_le l))
  obtain ⟨_,p,l⟩ := h x a y b _ ⟨_,w,le_rfl⟩ d
  obtain ⟨v,hv⟩ := toMathlib (G := (subgraph (input G) D).simple) p
  exact ⟨⟨v⟩,(SimpleGraph.dist_le v).trans (hv.trans_le l)⟩

theorem per_history (G : SimpleGraph V) (s : History V) (hk : 2 ≤ K) (hr : 4 ≤ R) :
    ∃ S : SimpleGraph V, Valid G S K R ∧ Strict G S (pool s 1) (pool s 2) ∧
      (S.edgeFinset.card:ℝ) ≤ C * Promote.bill (input G) K (R-4) s +
        supplement (input G) (pool s 1) (pool s 2) := by
  have empty : centers s K (K+1) = ∅ := by simp [centers]
  by_cases big : 8*R ≤ K
  · obtain ⟨D,c,t,b,f,j⟩ := stitch (input G) s hk (fun i => 4*1*R^i)
    let T : Cap (input G) (subgraph (input G) D) K R 1 2 :=
      ⟨centers s K,fun _ _ e => e.1,b,f,j,hr,rfl,empty⟩
    have g := T.longGuarantee big hk hr
    refine ⟨_,⟨g,Review36.read_fixed hk g,Wide36.capGraph T hk hr⟩,actual t,
      (Nat.cast_le.mpr ((edges _ _).trans c)).trans ?_⟩
    rw [Nat.cast_add]
    exact add_le_add (bill_bound (input G) s hk hr (Promote.weight R)
      (fun i _ => trimmed hr i)) le_rfl
  obtain ⟨D,c,t,b,f,j⟩ := stitch (input G) s hk (fun i => (R+2*1+2)^i)
  let T : Layers (input G) (subgraph (input G) D) K R 1 2 :=
    ⟨centers s K,fun _ _ e => e.1,b,f,j,empty⟩
  have g := T.longGuarantee hk hr
  refine ⟨_,⟨g,Review36.read_fixed hk g,Wide36.graph T hk hr⟩,actual t,
    (Nat.cast_le.mpr ((edges _ _).trans c)).trans ?_⟩
  rw [Nat.cast_add]
  exact add_le_add (bill_bound (input G) s hk hr (factor R)
    (fun i hi => inflated hr (by omega))) le_rfl

/-- One spanner per history. This uses the full strict purchase as the only
level-one purchase. No assumption on margin, distances, or growth of R is needed. -/
theorem full (G : SimpleGraph V) (hn : 0 < Fintype.card V) (hk : 2 ≤ K) (hr : 4 ≤ R) :
    let n := Fintype.card V
    ∃ S : History V → SimpleGraph V,
      (∀ s, Valid G (S s) K R ∧ Strict G (S s) (pool s 1) (pool s 2)) ∧
      chain (p n K R) K (fun s => ((S s).edgeFinset.card:ℝ)) ≤
        (6*C*K+2) * Z n K R := by
  intro n
  choose S v t c using fun s => Zero31.per_history G s hk hr
  refine ⟨S,fun s => ⟨v s,t s⟩,?_⟩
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
end Zero31
end
