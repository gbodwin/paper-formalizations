import Repair.Weights
import Directed.TieRunner
namespace Directed.Difference
open Finset Maker Adaptive Ties
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
  {P R : Finset (Pair V)} {U Z : Finset V} {w : Family V} {B : ℚ} {L n : ℕ}

structure Stable (G : V → V → Prop) (L : ℕ) (P : Finset (Pair V)) (U : Finset V)
    (w : Family V) (B : ℚ) : Prop where
  valid : OK G P U (real w) B
  pos : (0:ℝ) ≤ B
  grid : Whole L B
  entry : ∀ j ∈ P, ∀ i ∈ U, Whole L (w j i)
  small : W P U (real w) ≤ (Fintype.card V:ℝ)^3

theorem init (hl : 0 < L) :
    Stable G L (initial G L) univ (fun _ _ => 1/L) (1/L) := by
  have e : Whole L (1/L) := ⟨1, by rw [div_mul_cancel₀ _ (by positivity : (L:ℚ) ≠ 0),Int.cast_one]⟩
  have he : real (fun _ _ : _ => (1:ℚ)/L : Family V) = w0 L := by
    funext j x; simp [real,lift,w0]
  refine ⟨?_,by positivity,e,fun _ _ _ _ => e,?_⟩
  · rw [he,initial_eq G (by positivity)]
    push_cast
    exact Adaptive.start (by positivity)
  rw [he,initial_eq G (by positivity)]
  push_cast
  exact initial_mass (by exact_mod_cast hl)

variable (past : List (Finset V)) (log : Log V)
theorem candidate (h : Stable G L P U w B) :
    Stable G L P U (propose (policy G) past log P U w B) (4*B) := by
  have m := Ties.minimal G (policy G) past log (legal G) h.valid h.pos
  have b := h.pos
  refine ⟨by push_cast; exact m.valid,by push_cast; positivity,h.grid.four,
    fun j hj i _ => proposal G past log h.grid h.valid b h.entry j hj i,?_⟩
  exact (m.best _ ⟨h.valid.nn,fun j x hx => by linarith [h.valid.cap j x hx],
    h.valid.far⟩).trans h.small

theorem transition (h : Stable G L P U w B) (hp : R ⊆ P) (hz : Z ⊆ U) (cmp : ℚ → ℚ → Bool) :
    let e := Ties.cached (policy G) past log cmp P U w B
    Stable G L R Z e.1 e.2 := by
  have shrink {u : Family V} {c : ℚ} (s : Stable G L P U u c) : Stable G L R Z u c :=
    ⟨s.valid.shrink hp hz,s.pos,s.grid,fun j hj i hi => s.entry j (hp hj) i (hz hi),
     (W_mono s.valid hp hz).trans s.small⟩
  rw [Ties.same]
  simp only [refresh]
  split
  · exact shrink (candidate G past log h)
  exact shrink h

omit [LinearOrder V] [DecidableRel G] in
theorem numbers (h : Stable G L P U w B) (hl : 0 < L) (hn : L ≤ Fintype.card V) :
    (weight P U w).num.natAbs ≤ Fintype.card V ^ 4 ∧ (weight P U w).den ≤ Fintype.card V := by
  have t : Whole L (weight P U w) := Whole.sum P (fun j hj => Whole.sum U (h.entry j hj))
  have d := (t.den hl).trans hn
  have nn : 0 ≤ weight P U w := Rat.cast_nonneg (K:=ℝ) |>.mp (by rw [weight_cast]; exact W_nn h.valid)
  refine ⟨?_,d⟩
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [← fraction _ nn,weight_cast,Nat.cast_pow,pow_succ]
  exact mul_le_mul h.small (Nat.cast_le.mpr d) (by positivity) (by positivity)

theorem gate (h : Stable G L P U w B) (hl : 0 < L) (hn : L ≤ Fintype.card V)
    (h2 : 2 ≤ Fintype.card V) :
    let a := weight P U w
    let b := weight P U (propose (policy G) past log P U w B)
    let m := Fintype.card V
    m^(b.num.natAbs*a.den) ≤ 2^(m^6) ∧ (2:ℕ)^(a.num.natAbs*b.den) ≤ 2^(m^6) := by
  have ha := numbers G h hl hn
  have hb := numbers G (candidate G past log h) hl hn
  let m := Fintype.card V
  have aux {u v : ℕ} (a : u ≤ m^4) (b : v ≤ m) : m^(u*v) ≤ 2^(m^6) := by
    have e : m^6 = m*(m^4*m) := by ring
    rw [e,pow_mul 2]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=m)).le _ |>.trans
      (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul a b))
  exact ⟨aux hb.1 ha.2,(Nat.pow_le_pow_left h2 _).trans (aux ha.1 hb.2)⟩
end Directed.Difference
