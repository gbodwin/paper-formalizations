import Density.Digits
namespace VeryFaulty.Unit.Density.Scalar
open Finset Sum
open scoped Classical
variable {I J C U B : Type} {D h q : ℕ}

def clone (R : I → J → Prop) (c : I → J → B) (i : I) (t : J × B) :=
  R i t.1 ∧ c i t.1 = t.2

theorem massClone [Fintype I] [Fintype J] [Fintype B]
    (R : I → J → Prop) (c : I → J → B) :
    mass (clone R c) univ = mass R univ := by
  rw [swap,swap]
  apply sum_congr rfl
  intro i _
  have e : univ.filter (clone R c i) = (univ.filter (R i)).image (fun j => (j,c i j)) := by
    ext ⟨j,b⟩
    simp [clone]
  rw [e,card_image_of_injective]
  exact fun _ _ h => (Prod.mk.inj h).1

variable (R : I → J → Prop) (x : I ↪ Dig D) (t : J ↪ C × ℕ × ℕ)
    (a : I → J → Dig D) (lab : I → J → U)

def dye (h q : ℕ) (i : I) (j : J) := color q (line (x i) (a i j) h)
noncomputable def target (R : I → J → Prop) (x : I ↪ Dig D) (a : I → J → Dig D)
    (h q : ℕ) (v : J × Color D) : Dig D :=
  if g : ∃ i, clone R (dye x a h q) i v then line (x g.choose) (a g.choose v.1) h
  else fun _ => 0

theorem endpt
    (small : ∀ i j, R i j → ∀ k, line (x i) (a i j) h k < 2*q)
    (ends : ∀ i j, R i j → code q (line (x i) (a i j) h) = (t j).2)
    (i : I) (v : J × Color D) (p : clone R (dye x a h q) i v) :
    target R x a h q v = line (x i) (a i v.1) h := by
  have g : ∃ i, clone R (dye x a h q) i v := ⟨i,p⟩
  unfold target
  rw [dite_eq_left g]
  exact recover_digits (small _ _ g.choose_spec.1) (small _ _ p.1)
    (g.choose_spec.2.trans p.2.symm) ((ends _ _ g.choose_spec.1).trans (ends _ _ p.1).symm)

variable [Fintype I] [Fintype J] [Fintype U]
theorem scalarBound (hh : 1 < h) (r : ℤ)
    (sphere : ∀ i j, R i j → sq (vec (a i j)) = r)
    (small : ∀ i j, R i j → ∀ k, line (x i) (a i j) h k < 2*q)
    (ends : ∀ i j, R i j → code q (line (x i) (a i j) h) = (t j).2)
    (read : ∀ i j u v, R i j → R u v → lab i j = lab u v →
      (t j).1 = (t v).1 ∧ code q (line (x i) (a i j) 1) = code q (line (x u) (a u v) 1))
    {b : ℕ} (dense : Fintype.card I*Fintype.card J ≤ b*mass R univ) :
    Fintype.card I*Fintype.card J ≤ (4*(b*2^(2*D)))^(2*D+4)*Fintype.card U := by
  let c := dye x a h q
  let P := clone R c
  let W := J × Color D
  let m := fun i (j : W) => (lab i j.1,color q (line (x i) (a i j.1) 1))
  let Y := target R x a h q
  have sm (i j) (p : R i j) (k) : line (x i) (a i j) 1 k < 2*q := by
    apply lt_of_le_of_lt _ (small i j p k)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hh.le) _
  have recover (i j) (p : P i j) : Y j = line (x i) (a i j.1) h := endpt R x t a small ends i j p
  have dist (i j) (p : P i j) :
      distSq (vec (x i)) (vec (Y j)) = (h : ℤ)^2*r := by rw [recover i j p,distance,sphere _ _ p.1]
  have valid : Compatible P m univ (fun i => coeff (vec (x i)))
      (fun j => point ((h : ℤ)^2*r) (vec (Y j))) univ := by
    refine ⟨fun i j _ p => (equation _ _ _).mpr (dist _ _ p),?_⟩
    intro i j u v _ _ p z d e equal
    have same := Prod.mk.inj equal
    obtain ⟨tag,codeEq⟩ := read _ _ _ _ p.1 z.1 same.1
    have meet := recover_digits (sm _ _ p.1) (sm _ _ z.1) same.2 codeEq
    have wall (k) : ((h : ℤ)-1)*vec (x i) k + vec (Y j) k =
        ((h : ℤ)-1)*vec (x u) k + vec (Y v) k := by
      rw [recover i j p,recover u v z]
      have l : vec (line (x i) (a i j.1) 1) k = vec (line (x u) (a u v.1) 1) k := by rw [meet]
      simp only [vec,line,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at l ⊢
      linarith [congrArg (fun z => (h : ℤ)*z) l]
    obtain ⟨xx,yy⟩ := rigid (show (0 : ℤ) < h-1 by omega) (dist _ _ p) (dist _ _ z)
        ((equation _ _ _).mp d) ((equation _ _ _).mp e) wall
    have eY : Y j = Y v := funext fun k => by simpa [vec] using congrFun yy k
    rw [recover i j p,recover u v z] at eY
    exact ⟨x.injective (funext fun k => by simpa [vec] using congrFun xx k),
      Prod.ext (t.injective (Prod.ext tag ((ends _ _ p.1).symm.trans
        ((congrArg (code q) eY).trans (ends _ _ z.1)))))
        (p.2.symm.trans ((congrArg (color q) eY).trans z.2))⟩
  have many : Fintype.card I*(univ : Finset W).card ≤
      b*Fintype.card (Color D)*mass P univ := by
    unfold P W
    rw [massClone,card_univ,Fintype.card_prod,← mul_assoc,mul_right_comm b]
    exact Nat.mul_le_mul_right _ dense
  have z := density P m valid many
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,← mul_assoc,← mul_assoc] at z
  have l := Nat.le_of_mul_le_mul_right z (show 0 < Fintype.card (Color D) by
    simp [Color])
  simpa only [card_univ,Fintype.card_option,Color,Fintype.card_fun,Axis,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_bool,← two_mul] using l
end VeryFaulty.Unit.Density.Scalar
