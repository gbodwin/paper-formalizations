import Hierarchy.Epsilon
import Hierarchy.Size
set_option autoImplicit false
namespace Hierarchy.Upper
open scoped Classical
noncomputable section
variable {V : Type} {G S : Graph V} {x y : V} {γ ℓ K R d e : ℕ}

structure Profile (K R γ d e : ℕ) : Prop where
  short : d ≤ 2^K → e ≤ 4*γ*3^(K+1)
  two : 2^K ≤ d → 2^K * e ≤ 8*γ*3^(K+1)*d
  three : 3^K ≤ d → e ≤ 8*(K+2)*γ*d
  plateau : ∀ ℓ, 4 ≤ ℓ → ℓ ≤ R → ℓ^K ≤ d →
    ℓ*(ℓ-3)*e ≤ 4*(ℓ+1)*(ℓ+2)*γ*d
  large : ∀ ℓ, 4 ≤ ℓ → ℓ ≤ R → ℓ^K ≤ d →
    ℓ*(ℓ-3)*e ≤ (4*K+6)*(ℓ+2)*γ*d
  affine : ∀ ℓ, 4 ≤ ℓ → ℓ ≤ R →
    ℓ*(ℓ-3)*e ≤ (4*K+2)*(ℓ+2)*γ*d + 4*(ℓ+2)*γ*ℓ^K
  mixed : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (4*(K:ℝ)+10)*γ/ε ≤ R →
    (e:ℝ) ≤ ε*d + γ*(((4*(K:ℝ)+448)*γ/ε)^(K-1))

theorem Layers.profile (T : Layers G S K R γ (2*γ)) (hg : 0 < γ) (hk : 2 ≤ K)
    (hr : 4 ≤ R) (w : Walk G.adj x y d) (best : ∀ t, Near S x y (d+t) → e ≤ t) :
    Profile K R γ d e := by
  cases K with
  | zero => omega
  | succ k =>
    constructor
    · intro hd
      exact (best _ (T.stretch (by decide : 2 ≤ 2) (by omega) hg w hd)).trans
        (small_two hg _).2
    · intro hd
      obtain ⟨u,g,h⟩ := T.ratio hg (by decide : 2 ≤ 2) (by omega) w hd
      apply (Nat.mul_le_mul_left _ (best _ g)).trans
      apply h.trans
      linarith only [Nat.mul_le_mul_right d (small_two hg (k+1)).2]
    · intro hd
      obtain ⟨u,g,h⟩ := T.ratio hg (by decide : 2 ≤ 3) (by omega) w hd
      apply (best _ g).trans
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^(k+1) by positivity)
      linarith only [h,Nat.mul_le_mul_right d (small_three hg (k+1)).2]
    · intro l hl hR hd
      obtain ⟨u,g,h⟩ := T.plateau hg hl hR (by omega) _ _ _ w
      apply (Nat.mul_le_mul_left _ (best _ g)).trans
      linarith only [h,Nat.mul_le_mul_left (4*(l+2)*γ) hd]
    · intro l hl hR hd
      obtain ⟨u,g,h⟩ := T.globalBound hg hl hR (by omega) _ _ _ w
      apply (Nat.mul_le_mul_left _ (best _ g)).trans
      linarith only [h,Nat.mul_le_mul_left (4*(l+2)*γ) hd]
    · intro l hl hR
      obtain ⟨u,g,h⟩ := T.globalBound hg hl hR (by omega) _ _ _ w
      exact (Nat.mul_le_mul_left _ (best _ g)).trans h
    · intro ε he he' hR
      obtain ⟨u,g,h⟩ := T.epsilon hg hk he he' hR w
      exact (Nat.cast_le.mpr (best _ g)).trans h

def input (G : SimpleGraph V) : Graph V := ⟨G.Adj,fun h => h.symm,fun _ h => h.ne rfl⟩

theorem edges [Fintype V] (G : Graph V) (D : Edges V) :
    (subgraph G D).simple.edgeFinset.card ≤ D.card := by
  apply le_trans _ (Finset.card_image_le (f := fun p : V × V => s(p.1,p.2)))
  apply Finset.card_le_card
  intro p h
  obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective p
  have a : (subgraph G D).adj x y := (subgraph G D).simple.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp h)
  rcases a.2 with t|t
  · exact Finset.mem_image.mpr ⟨_,t,rfl⟩
  · exact Finset.mem_image.mpr ⟨_,t,Sym2.eq_swap⟩

def Satisfies (G S : SimpleGraph V) (K R γ : ℕ) :=
  S ≤ G ∧ ∀ x y, G.Reachable x y → S.Reachable x y ∧
    Profile K R γ (G.dist x y) (S.dist x y - G.dist x y)

theorem Layers.satisfies (T : Layers G S K R γ (2*γ)) (hg : 0 < γ) (hk : 2 ≤ K)
    (hr : 4 ≤ R) : Satisfies G.simple S.simple K R γ := by
  refine ⟨fun {_ _} h => T.sub _ _ h,?_⟩
  intro x y p
  have w := ((shortest_iff (G := G)).mpr ⟨p,rfl⟩).1
  obtain ⟨_,⟨_,u,_⟩,_⟩ := T.coarse hg (by decide : 2 ≤ 2) (by omega) _ _ _ w
  obtain ⟨q,_⟩ := toMathlib (G := S.simple) u
  refine ⟨⟨q⟩,T.profile hg hk hr w ?_⟩
  rintro t ⟨m,v,l⟩
  obtain ⟨q,hq⟩ := toMathlib (G := S.simple) v
  have := SimpleGraph.dist_le q
  omega

/-- A single spanner works simultaneously for all listed scales
and all admissible accuracies. -/
theorem theorem_3_6 [Fintype V] (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (hk : 2 ≤ K) (hr : 4 ≤ R) :
    ∃ S : SimpleGraph V, (S.edgeFinset.card:ℝ) ≤
      (2*(K:ℝ)+10)*(Fintype.card V:ℝ)^exponent (K+1) * ((R:ℝ)+4)^hPower K ∧
      Satisfies G S K R 1 := by
  obtain ⟨D,c,⟨T⟩⟩ := construct (input G) hn (by omega : 1 ≤ K) R
  refine ⟨_,?_,T.satisfies (by decide) hk hr⟩
  rw [mul_assoc]
  exact (Nat.cast_le.mpr ((edges _ _).trans c)).trans (size_coarse hn K R)
end
end Hierarchy.Upper
