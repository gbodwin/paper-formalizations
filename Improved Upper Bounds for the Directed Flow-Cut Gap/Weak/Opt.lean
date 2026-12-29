import Weak.Min
noncomputable section
namespace Directed.Grid
open Finset Adaptive
open scoped Classical
variable {L : ℕ} [NeZero L] {P : Finset (Pair (Node L))}

def opt (p : Pair (Node L)) : Node L → ℝ :=
  if p = key L then special else if Can arc univ p.1 p.2 then common else fun _ => (0:ℝ)

theorem optimal (sub : P ⊆ pairs L) : Min arc P univ (1/L) opt := by
  have ok : OK arc P univ opt (4*(1/L)) := by
    have cap (p : Pair (Node L)) (x : Node L) : 0 ≤ opt p x ∧ opt p x ≤ 4*(1/L) := by
      obtain ⟨r,s,t,u⟩ := limits x
      unfold opt
      split_ifs <;> constructor <;> linarith
    refine ⟨fun j x => (cap j.val x).1,fun j x _ => (cap j.val x).2,?_⟩
    intro j S c
    have e : Can arc univ j.val.1 j.val.2 := c.mono (subset_univ _)
    by_cases h : j.val = key L
    · rw [h,opt,ite_eq_left rfl]; exact sf _ (by rwa [← h])
    obtain ⟨_,_,a1,a2,_⟩ := (classify (sub j.property) c).resolve_left h
    rw [opt,ite_eq_right h,ite_eq_left e]
    exact cf a1 a2 S c
  refine ⟨ok,by simp,?_⟩
  intro z v
  apply sum_le_sum
  intro p hp
  have nn := v.nn ⟨p,hp⟩
  have far := v.far ⟨p,hp⟩
  change Far arc (z p) p.1 p.2 at far
  unfold opt
  split
  next he =>
    subst p
    rw [bills.2]
    exact low _ nn far
  split
  next c => rw [bills.1]; exact far _ c
  simp only [sum_const_zero]
  exact sum_nonneg fun i _ => nn _

def dense (P : Finset (Pair (Node L))) := ∀ i j, heavy i j ∈ P

theorem many (d : dense P) :
    (L:ℝ)^4 ≤ W P univ opt ∧ L^4 ≤ P.card := by
  let f (p : Block L × Block L) := heavy p.1 p.2
  have inj : Function.Injective f := by rintro ⟨i,j⟩ ⟨r,s⟩; simp [f,heavy,left,right]
  have sub : univ.image f ⊆ P := image_subset_iff.mpr fun _ _ => d _ _
  have n : (univ.image f).card = L^4 := by
    rw [card_image_of_injective _ inj]
    simp [Block]; ring
  refine ⟨?_,by rw [← n]; exact card_le_card sub⟩
  have t (p : Block L × Block L) : ∑ x, opt (f p) x = 1 := by
    obtain ⟨_,_,_,s⟩ := alongA (x:=(f p).1) (y:=(f p).2) trivial trivial rfl le_rfl
    rw [show opt (f p) = common from by
      rw [opt,ite_eq_right (by simp [key,heavy,f,left]),ite_eq_left (s.mono (subset_univ _))]]
    exact bills.1
  have nn (j : Pair (Node L)) (x) : 0 ≤ opt j x := by
    unfold opt; split_ifs
    · exact (limits _).2.2.1
    · exact (limits _).1
    exact le_rfl
  unfold W
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => sum_nonneg fun j _ => nn i j))
  rw [sum_image inj.injOn]
  simp [t,Block]; exact le_of_eq (by ring)

theorem upper_mass (d : dense P) : W P univ opt ≤ 2 * P.card := by
  have h (p : Pair (Node L)) : ∑ x, opt p x ≤ 1 + (if p = key L then (L:ℝ) else 0) := by
    unfold opt
    split
    · rw [bills.2]; linarith
    split
    · rw [bills.1]; linarith
    simp
  have low : (L:ℝ) ≤ P.card := by
    exact_mod_cast (Nat.le_self_pow (by decide : 4≠0) L).trans (many d).2
  apply (sum_le_sum (s:=P) fun p _ => h p).trans
  rw [sum_add_distrib]
  simp only [sum_const,nsmul_eq_mul,mul_one,sum_ite_eq']
  split <;> linarith

theorem switch (d : dense P) {ρ : ℝ} (pos : 0 < ρ) (small : ρ < L) :
    ρ * W P univ opt < W P univ (w0 L) := by
  have h := many d
  have nz := NeZero.pos L
  have hp : 0 < (P.card:ℝ) := Nat.cast_pos.mpr ((show 0 < L^4 by positivity).trans_le h.2)
  have u : (2:ℝ)*L < Fintype.card (Node L)/L := by
    rw [nodes,lt_div_iff₀ (by positivity)]
    push_cast; nlinarith
  unfold W w0
  simp only [sum_const,card_univ,nsmul_eq_mul,one_div,← div_eq_mul_inv]
  apply (mul_le_mul_of_nonneg_left (upper_mass d) pos.le).trans_lt
  linarith [mul_lt_mul_of_pos_left u hp,mul_lt_mul_of_pos_right small hp]
end Directed.Grid
