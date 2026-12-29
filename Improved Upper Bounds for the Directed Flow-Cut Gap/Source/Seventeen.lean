import Source.Balance
noncomputable section
namespace Directed.Source
open Finset Witness Adaptive Maker
open scoped Classical

def multiplier (n : ℕ) (A ρ : ℝ) := 2048*ρ*A*(128*A)^4*(rounds n+2:ℝ)

theorem combine {n c h N : ℕ} {σ L A ρ w v : ℝ}
    (ha : 1 ≤ A) (hr : 0 ≤ ρ) (lp : 0 < L) (sp : 0 < σ)
    (lo : L^3 ≤ n*σ^2) (up : n*σ^2 ≤ 32*L^3)
    (hp : 0 < h) (d : L ≤ 32*A*(4*(h:ℝ)-1)) (w0 : 0 ≤ w)
    (mass : w ≤ 8*ρ*A*N) (base : (N:ℝ)*h^2 ≤ n*(c:ℝ)) {τ : ℝ}
    (g : 1/(256*A) ≤ h*(1/L)-τ) (b : 1/L+2*τ ≤ 2*σ/L)
    (eq : τ = σ/((128*A)^2*L))
    (v0 : 0 ≤ v) (a : Alternative c n h (rounds n) (1/L) τ v) :
    w^2*L^3 ≤ (n:ℝ)^3*(multiplier n A ρ*v)^2 := by
  have u : L ≤ 128*A*h := by linarith
  have h1 : 1 ≤ 128*A := by linarith
  have bound : (c:ℝ)*σ ≤ 256*(h:ℝ)^2*(128*A)^4*(rounds n+2:ℝ)*v := by
    rcases a with y|y
    · rw [eq] at y
      exact dense (by positivity) h1 u lp v0 y
    exact sparse (by positivity) (by linarith) u lp sp v0 up
      (by rw [show 2*(128*A)=256*A by ring]; exact g) b y
  have x : w*σ ≤ n*(multiplier n A ρ*v) := by
    apply le_of_mul_le_mul_right _ (show 0 < (h:ℝ)^2 by positivity)
    have ap : 0<A := by linarith
    calc
      _ ≤ 8*ρ*A*N*σ*h^2 := by gcongr
      _ = 8*ρ*A*((N:ℝ)*h^2)*σ := by ring
      _ ≤ 8*ρ*A*(n*(c:ℝ))*σ := by gcongr
      _ = 8*ρ*A*n*(c*σ) := by ring
      _ ≤ 8*ρ*A*n*(256*(h:ℝ)^2*(128*A)^4*(rounds n+2:ℝ)*v) := by gcongr
      _ = _ := by unfold multiplier; ring
  calc
    _ ≤ w^2*(n*σ^2) := by gcongr
    _ = n*(w*σ)^2 := by ring
    _ ≤ n*(n*(multiplier n A ρ*v))^2 := by gcongr
    _ = _ := by ring

variable {V : Type} [Fintype V] [LinearOrder V]
  {P : Finset (Pair V)} {U : Finset V} {w y : Weights V} {B ρ L A : ℝ}
  {G : V → V → Prop} [DecidableRel G]

theorem lemma17 (v : OK G P U w B) (hb : 0 ≤ B) (ha : 1 ≤ A)
    (hl : 32*A ≤ L) (hi : L ≤ Fintype.card V) (big : (Fintype.card V:ℝ) ≤ L^3)
    (cap : B ≤ A/L) (m : Min G P U B y)
    (stay : W P U w ≤ ρ * W P U y) (hr : 0 ≤ ρ) (pos : 0 < W P U w) :
    let n := Fintype.card V
    ∃ a b, Rel G U a b ∧ (W P U w)^2*L^3 ≤
      (n:ℝ)^3*(multiplier n A ρ*Q P (dist G w) (a,b))^2 := by
  obtain ⟨σ,lo,up,p,r⟩ := rounded (by linarith) hi big
  obtain ⟨h,N,c,hp,x,_,cost,base,g,t,a,b,rel,alt⟩ :=
    active v hb ha hl cap m stay hr pos lo up
  have nn : 0 ≤ Q P (dist G w) (a,b) := sum_nonneg (fun _ _ => le_max_left ..)
  exact ⟨a,b,rel,combine ha hr (by linarith) (by linarith) p r hp x pos.le cost base g t rfl nn alt⟩

omit [Fintype V] [LinearOrder V] [DecidableRel G] in
theorem zero17 (e : W P U w = 0) (u : U.Nonempty) (n : ℕ) (F : ℝ) :
    ∃ a b, Rel G U a b ∧ (W P U w)^2*L^3 ≤ (n:ℝ)^3*(F*Q P y (a,b))^2 := by
  obtain ⟨a,h⟩ := u
  exact ⟨a,a,⟨h,h,.refl _⟩,by rw [e]; norm_num; positivity⟩
end Directed.Source
