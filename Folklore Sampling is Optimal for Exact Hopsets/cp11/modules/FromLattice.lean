import RoundBase
import Cited
import Mathlib.Data.Finset.Sort
namespace BH.Source
open Finset
open Classical

def Vectors (A r₀ : ℕ) := ∀ r ≥ r₀, ∃ (k : ℕ) (x y : ℕ → ℝ),
    ConvexData k r x y ∧ r^2 ≤ A*(k+2) ∧ k+2 ≤ A*r^2

theorem sort_vectors {W : Finset (ℤ × ℤ)} {r k : ℕ}
    (size : W.card = k+2)
    (pos : ∀ a ∈ W, 0 < a.1 ∧ 0 < a.2 ∧ Cited.dot a a ≤ ((r:ℤ)^3)^2)
    (exp : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → Cited.dot a b < Cited.dot a a) :
    ∃ x y, ConvexData k r x y := by
  have reverse (a) (ha : a ∈ W) (b) (hb : b ∈ W) (ne : a ≠ b) (le : a.2 ≤ b.2) : b.1 < a.1 := by
    by_contra! h
    have t := exp a ha b hb ne
    obtain ⟨p,q,_⟩ := pos a ha
    unfold Cited.dot at t
    exact (not_le_of_gt t) (add_le_add (mul_le_mul_of_nonneg_left h p.le)
      (mul_le_mul_of_nonneg_left le q.le))
  have inj : Set.InjOn Prod.snd (↑W : Set (ℤ × ℤ)) := by
    intro a ha b hb e
    by_contra ne
    exact (reverse a ha b hb ne e.le).asymm (reverse b hb a ha (Ne.symm ne) e.ge)
  let S := W.image Prod.snd
  have hS : S.card = k+2 := (card_image_iff.mpr inj).trans size
  let e := S.orderEmbOfFin hS
  have get (i : Fin (k+2)) : ∃ p ∈ W, p.2 = e i :=
    mem_image.mp (S.orderEmbOfFin_mem hS i)
  let w := fun i : ℕ => if h : i < k+2 then (get ⟨i,h⟩).choose else (0,0)
  have mem (i : ℕ) (hi : i < k+2) : w i ∈ W ∧ (w i).2 = e ⟨i,hi⟩ := by
    simp only [w,hi,↓reduceDIte]
    exact (get ⟨i,hi⟩).choose_spec
  have strict (i j : ℕ) (ij : i < j) (hj : j < k+2) : (w i).2 < (w j).2 := by
    rw [(mem i (ij.trans hj)).2,(mem j hj).2]
    exact e.strictMono (show (⟨i,ij.trans hj⟩:Fin (k+2)) < ⟨j,hj⟩ from ij)
  refine ⟨fun i => ((w i).1:ℝ),fun i => ((w i).2:ℝ),?_⟩
  constructor
  · intro i _
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  · intro i hi
    obtain ⟨p,q,h⟩ := pos _ (mem i hi).1
    unfold Cited.dot at h
    have x : (w i).1 ≤ (r:ℤ)^3 := by
      by_contra! gt
      nlinarith [show (0:ℤ) ≤ (r:ℤ)^3 by positivity]
    have y : (w i).2 ≤ (r:ℤ)^3 := by
      by_contra! gt
      nlinarith [show (0:ℤ) ≤ (r:ℤ)^3 by positivity]
    exact ⟨by exact_mod_cast p,by exact_mod_cast q,by exact_mod_cast x,by exact_mod_cast y⟩
  · intro i j ij hj
    have mi := (mem i (ij.trans hj)).1
    have mj := (mem j hj).1
    have l := strict i j ij hj
    have rev := reverse _ mi _ mj (fun h => l.ne (congrArg Prod.snd h)) l.le
    exact_mod_cast (mul_lt_mul_of_pos_left rev (pos _ mi).2.1).trans
      ((mul_comm _ _).trans_lt (mul_lt_mul_of_pos_left l (pos _ mi).1))
  intro i j hi hj ne
  have diff : w i ≠ w j := by
    intro eq
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact (strict i j lt hj).ne (congrArg Prod.snd eq)
    exact (strict j i lt hi).ne (congrArg Prod.snd eq.symm)
  have a := exp _ (mem i hi).1 _ (mem j hj).1 diff
  unfold Cited.dot at a
  exact_mod_cast a

theorem from_citation (external : Cited.lemma8Statement) :
    ∃ A r₀, 1 ≤ A ∧ 1 ≤ r₀ ∧ Vectors A r₀ := by
  obtain ⟨B,s,h⟩ := external
  let A := B+1
  have big : B ≤ A^3 := by
    have j := Nat.pow_le_pow_right (show 0 < A by unfold A;omega) (by decide : 1 ≤ 3)
    rw [pow_one] at j
    exact (Nat.le_succ _).trans j
  refine ⟨A,B+s+2,Nat.succ_pos _,by omega,?_⟩
  intro r hr
  have rp : 0 < r := by omega
  have rc := Nat.pow_le_pow_right rp (by decide : 1 ≤ 3)
  rw [pow_one] at rc
  obtain ⟨W,low,high,p,e⟩ := h (r^3) (by omega)
  have l : r^2 ≤ A*W.card := by
    by_contra! gt
    have c := Nat.pow_lt_pow_left gt (by decide : (3:ℕ) ≠ 0)
    rw [mul_pow] at c
    linarith only [c,low,Nat.mul_le_mul_right (W.card^3) big]
  have u : W.card ≤ A*r^2 := by
    by_contra! gt
    have c := Nat.pow_lt_pow_left gt (by decide : (3:ℕ) ≠ 0)
    rw [mul_pow] at c
    linarith only [c,high,Nat.mul_le_mul_right ((r^2)^3) big]
  have c : 2 ≤ W.card := by
    by_contra! lt
    have t := Nat.mul_le_mul_left A (show W.card ≤ 1 by omega)
    rw [mul_one] at t
    have a := Nat.pow_le_pow_right rp (by decide : 1 ≤ 2)
    rw [pow_one] at a
    unfold A at *
    omega
  obtain ⟨k,eq⟩ : ∃ k, W.card=k+2 := ⟨W.card-2,by omega⟩
  obtain ⟨x,y,conv⟩ := sort_vectors (r:=r) eq (by push_cast at p; exact p) e
  rw [eq] at l u
  exact ⟨k,x,y,conv,l,u⟩
end BH.Source
