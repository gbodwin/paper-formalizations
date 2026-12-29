import Obstacle.Premise
namespace VeryFaulty.Unit.AB
open OracleFamily
set_option exponentiation.threshold 400000

theorem instance36 {h β : ℕ} (hh : 2^160 ≤ h) (hg : 2*β < h) :
    ∃ Z : OracleFamily, Fintype.card Z.V ≤ h^1903 ∧ Z.Requires β (h^1947) := by
  classical
  have hh' : 2^60 ≤ h := by omega
  obtain ⟨sz,G,O,X,Y,y,hx,hy,ne,_,_,_,c⟩ := premise hh'
  obtain ⟨s,_,b,r⟩ := rates hh'
  have p : 0 < h := by omega
  have cap : Fintype.card (Sources h)*h ≤ h^951 := by unfold Sources; rw [s]; exact le_of_eq (by ring)
  have cap' : Fintype.card (Targets h) ≤ (2^51*h^634)*(2^50*h^633) := by
    apply b.trans
    calc
      _ ≤ 2^51*(2^50*h^1267) := Nat.le_mul_of_pos_left _ (by decide)
      _ = _ := by ring
  have sp : 2^50*h^633*h < 2^51*h^634 := by
    rw [mul_assoc,← pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  obtain ⟨Z,k,req⟩ := glue hx hy ne c hg (by positivity) (by positivity) cap cap' sp
  refine ⟨Z,?_,?_⟩
  · apply k.trans
    rw [sz]
    calc
      _ = (5+10*(2^51)^3)*h^1902 := by ring
      _ ≤ h*h^1902 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  · unfold Demands at req
    rwa [r] at req

/-- v1 Theorem 3.6 via alternating sphere layers, extended edges and
incidence cliques, using the one- and two-cut identified selectors. -/
theorem theorem36 {u n : ℕ} (hu : 2^160 ≤ u) (hn : u^3806 ≤ n) :
    ∃ (Z : OracleFamily) (β : ℕ), Fintype.card Z.V = n ∧ n ≤ β^3807 ∧
      ∀ (State : Type) [Fintype State] (bits : ℕ), Fintype.card State < 2^(bits+1) →
        ∀ (enc : Edges Z.V → State) (dec : State → Edges Z.V → Set ℕ),
          (∀ r, Approx enc dec (Z.E r) Z.s Z.t 3 β) → n^101 ≤ bits^100 := by
  obtain ⟨t,ht,lo,hi⟩ := choose_scale (by decide) (by omega) hn
  have ht' : 2 < t := by omega
  obtain ⟨Z,sz,hz⟩ := instance36 (h := t^2) (β := t)
    ((hu.trans ht).trans (Nat.le_pow (by decide))) (by nlinarith)
  obtain ⟨W,card,hw⟩ := resize hz (sz.trans (show (t^2)^1903 ≤ n by rw [← pow_mul]; exact lo))
  refine ⟨W,t,card,hi,?_⟩
  intro State inst bits hsize enc dec ok
  have large := hw State bits hsize enc dec ok
  calc
    _ ≤ (t^3807)^101 := Nat.pow_le_pow_left hi 101
    _ ≤ ((t^2)^1947)^100 := by
      rw [← pow_mul,← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ bits^100 := Nat.pow_le_pow_left large _
end VeryFaulty.Unit.AB
