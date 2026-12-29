import Source.Cases
noncomputable section
namespace Directed.Source
open Finset Witness Adaptive Maker
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V]
  {P : Finset (Pair V)} {U : Finset V} {w y : Weights V} {B ε ρ L A : ℝ}
  {G : V → V → Prop} [DecidableRel G] {h : ℕ}

theorem split_bounds (ha : 1 ≤ A) (hl : 32*A ≤ L)
    (x : L ≤ 32*A*(4*(h:ℝ)-1)) {σ : ℝ} (lo : 1 ≤ σ) (up : σ ≤ L) :
    let τ := σ/((128*A)^2*L)
    τ ≤ h*(1/L) ∧ 1/(256*A) ≤ h*(1/L)-τ ∧ 1/L+2*τ ≤ 2*σ/L := by
  have ap : 0<A := by linarith
  have lp : 0<L := by linarith
  have t : σ/((128*A)^2*L) ≤ 1/(256*A) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left up ap.le,
      mul_le_mul_of_nonneg_right (show A ≤ A^2 by nlinarith) lp.le]
  have b : 1/(128*A) ≤ h*(1/L) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) lp]; linarith
  have q : 1/(128*A) = 2*(1/(256*A)) := by ring
  have e : σ/((128*A)^2*L) ≤ σ/(2*L) := by
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    gcongr; nlinarith
  dsimp only
  refine ⟨by linarith [show 0 < 1/(256*A) by positivity],by linarith,?_⟩
  have u : 1/L ≤ σ/L := by gcongr
  linarith only [u,e,show σ/(2*L)=σ/L/2 by ring,show 2*σ/L=2*(σ/L) by ring]

theorem active (v : OK G P U w B) (hb : 0 ≤ B) (ha : 1 ≤ A)
    (hl : 32*A ≤ L) (cap : B ≤ A/L) (m : Min G P U B y)
    (stay : W P U w ≤ ρ * W P U y) (hr : 0 ≤ ρ) (pos : 0 < W P U w)
    {σ : ℝ} (lo : 1 ≤ σ) (up : σ ≤ L) :
    let n := Fintype.card V
    let τ := σ/((128*A)^2*L)
    ∃ h N c : ℕ, 0 < h ∧ L ≤ 32*A*(4*(h:ℝ)-1) ∧ 4*(h:ℝ)-1 ≤ L ∧
      W P U w ≤ 8*ρ*A*N ∧ (N:ℝ)*h^2 ≤ n*(c:ℝ) ∧
      1/(256*A) ≤ h*(1/L)-τ ∧ 1/L+2*τ ≤ 2*σ/L ∧
      ∃ a b, Rel G U a b ∧ Alternative c n h (rounds n) (1/L) τ (Q P (dist G w) (a,b)) := by
  intro n τ
  have lp : 0<L := by linarith
  obtain ⟨h,T,hp,x,z,g,p⟩ := lemma18 v hb ha hl cap m stay hr
  let I := Σ j, ↥(T j)
  have nh : Nonempty I := by
    apply Fintype.card_pos_iff.mp
    by_contra! bad
    have e : Fintype.card I = 0 := by omega
    change W P U w ≤ 8*ρ*A*Fintype.card I at p
    rw [e,Nat.cast_zero,mul_zero] at p
    exact pos.not_ge p
  let q : I → Tile V h := fun i => i.2.val
  let tag : I → ↥P := fun i => i.1
  let d := fun j : ↥P => dist G w j.val
  have good : ∀ i, Good (Rel G U) (d (tag i)) (1/L) (q i) :=
    fun i => (g i.1).1.1 _ i.2.property
  have dis : ∀ i j, tag i = tag j → ∀ u ∈ (q i).used, u ∈ (q j).used → i=j := by
    rintro ⟨a,i⟩ ⟨b,j⟩ e u hi hj
    change a = b at e
    subst b
    have r : i = j := Subtype.ext ((g a).1.2 _ i.property _ j.property _ hi hj)
    rw [r]
  have hd : h ≤ 2^rounds n := by
    obtain ⟨i⟩ := nh
    have k := Fintype.card_le_of_injective (q i).back (good i).back
    rw [Fintype.card_fin] at k
    exact k.trans Nat.lt_log2_self.le
  obtain ⟨gap,width,small⟩ := split_bounds ha hl x lo up
  have t : 0 ≤ τ := by
    have ap : 0<A := by linarith
    have sp : 0<σ := by linarith
    unfold τ
    positivity
  obtain ⟨c,bound,a,b,rel,case'⟩ := charging (by positivity) t gap hp good dis hd
  refine ⟨h,_,c,hp,x,z,p,bound,width,small,a,b,rel,?_⟩
  rw [Q_eq]; exact case'
end Directed.Source
