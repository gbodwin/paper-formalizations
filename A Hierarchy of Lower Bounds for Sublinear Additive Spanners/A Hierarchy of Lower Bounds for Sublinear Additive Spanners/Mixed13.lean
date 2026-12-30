import Build13
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Fintype
open scoped Classical
noncomputable section
namespace Walk13
variable {V : Type} {G S : Graph V} {x y : V} {γ ℓ K R d : ℕ} {ε : ℝ}

theorem System.mixed (T : System G S K R γ) (hg : 0 < γ) (hk : 2 ≤ K)
    (he : 0 < ε) (he' : ε ≤ 1) (hr : (4*(K:ℝ)+10)*γ/ε ≤ R) :
    Preserves G.simple S.simple
      (fun d => (1+ε)*d + γ*(((4*(K:ℝ)+448)*γ/ε)^(K-1))) := by
  let l := ⌈(4*(K:ℝ)+10)*γ/ε⌉₊
  have hlo : 4 ≤ l := by
    have hg' : (1:ℝ) ≤ γ := by exact_mod_cast hg
    have h := (div_le_iff₀ he).mp (show (4*(K:ℝ)+10)*γ/ε ≤ l from Nat.le_ceil _)
    have h' : (4:ℝ) ≤ l := by
      nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ (l:ℝ)) he']
    exact_mod_cast h'
  have hhi : l ≤ R := Nat.ceil_le.mpr hr
  refine ⟨fun {_ _} a => T.sub _ _ a,?_⟩
  intro u v p
  have w := ((shortest_iff (G := G)).mpr ⟨p,rfl⟩).1
  cases K with
  | zero => omega
  | succ k =>
    obtain ⟨e,⟨_,g,hg'⟩,h⟩ := T.globalBound hg hlo hhi (by omega) _ _ _ w
    have a := affine_epsilon hk hg he he' (show l = _ from rfl) h
    obtain ⟨b,hb⟩ := toMathlib (G := S.simple) g
    have c := Nat.cast_le (α := ℝ) |>.mpr ((SimpleGraph.dist_le b).trans (hb.le.trans hg'))
    rw [Nat.cast_add] at c
    refine ⟨⟨b⟩,?_⟩
    dsimp only
    linarith only [c,a]

theorem mixed [Fintype V] (G : SimpleGraph V) (hg : 0 < γ)
    (hn : 0 < card V) (h : ↑(2*γ+1 : ℕ) ≤ G.egirth) (hk : 2 ≤ K)
    (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ S : SimpleGraph V, (S.edgeFinset.card:ℝ) ≤
      (2*(K:ℝ)+10*γ+11)*(card V:ℝ)^((1:ℝ)+1/den γ K) *
        (((4*(K:ℝ)+13)*γ/ε)^highH γ K) ∧
      Preserves G S (fun d => (1+ε)*d + γ*(((4*(K:ℝ)+448)*γ/ε)^(K-1))) := by
  let r := ⌈(4*(K:ℝ)+10)*γ/ε⌉₊
  have hr : (4*(K:ℝ)+10)*γ/ε ≤ r := Nat.le_ceil _
  have hg' : (1:ℝ) ≤ γ := by exact_mod_cast hg
  obtain ⟨D,b,⟨T⟩⟩ := Walk13.highBuild (G := input G) h hg hn (by omega : 1 ≤ K) r
  refine ⟨_,(Nat.cast_le.mpr (edges _ _)).trans (b.trans ?_),T.mixed hg hk he he' hr⟩
  unfold Walk13.highSize
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow (by positivity) _ (by unfold highH;positivity)
  have hu : (r:ℝ) < (4*(K:ℝ)+10)*γ/ε+1 := Nat.ceil_lt_add_one (by positivity)
  push_cast
  apply (le_div_iff₀ he).mpr
  have z := mul_lt_mul_of_pos_right hu he
  rw [add_mul,div_mul_cancel₀ _ he.ne'] at z
  nlinarith
end Walk13
end
