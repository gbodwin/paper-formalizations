import Obstacle.Gap
namespace VeryFaulty.Unit.AB
open Finset Matching Tracks
variable {D M h : ℕ} {A : Type}

theorem sphere [Fintype A] (size : (D*M^2+1)*Fintype.card A < M^D) :
    ∃ f : A ↪ Box D M, ∀ a b, norm (f a) = norm (f b) := by
  classical
  let n : Box D M → Fin (D*M^2+1) := fun x => ⟨norm x,by
    apply Nat.lt_succ_of_le
    exact (sum_le_sum (s := univ) (fun i _ => Nat.pow_le_pow_left (x i).isLt.le 2)).trans
      (by simp)⟩
  by_contra no
  have small (z) : Fintype.card {x // n x = z} ≤ Fintype.card A := by
    by_contra! big
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le big.le
    exact no ⟨e.trans (Function.Embedding.subtype _),fun r s =>
      congrArg Fin.val ((e r).property.trans (e s).property.symm)⟩
  have hh : Fintype.card (Fin (D*M^2+1)) * Fintype.card A < Fintype.card (Box D M) := by
    simpa only [Box,Fintype.card_fun,Fintype.card_fin] using size
  apply hh.not_ge
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv n), Fintype.card_sigma]
  exact (sum_le_sum (s := univ) (fun i _ => small i)).trans (by simp)

abbrev Grid (D M h : ℕ) := Box D ((h+1)*M)
variable (f : A ↪ Box D M)
def place (s : Box D M) (a : A) (i : Fin (h+1)) : Grid D M h :=
  fun j => Parabola.offset (s j) (f a j).val (f a j).isLt.le i
def start (h : ℕ) (s : Box D M) : Grid D M h :=
  fun j => Parabola.offset (s j) 0 (Nat.zero_le _) 0
theorem start_inj (h : ℕ) : Function.Injective (start (D := D) (M := M) h) := by
  intro s t eq; funext j
  apply Fin.ext; simpa [start,Parabola.offset] using congrArg Fin.val (congrFun eq j)
theorem inj (a : A) (i : Fin (h+1)) : Function.Injective (fun s => place f s a i) := by
  intro s t eq; funext j
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val (congrFun eq j)))

def score (a : A) (p : Grid D M h) := ∑ j, 2*(f a j).val*(p j).val
theorem inc (a b : A) (s : Box D M) (i : Fin h) :
    score f a (place f s b i.succ) =
    score f a (place f s b i.castSucc) + Parabola.step (f a) (f b) := by
  unfold score Parabola.step; rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [place,Parabola.offset,Fin.val_succ,Fin.val_castSucc]; ring

def tag (s : Box D M) (a : A) (i : Fin (h+1)) (p : Grid D M h) :=
  if score f a p < score f a (place f s a i) then 0
  else if p = place f s a i then 1 else 2

variable (flat : ∀ a b, norm (f a) = norm (f b))
include flat in
theorem off (s t : Box D M) (a b : A) (i : Fin h) (ne : b ≠ a)
    (hl : tag f s a i.castSucc (place f t b i.castSucc) ≤ 1) :
    tag f s a i.succ (place f t b i.succ) = 0 := by
  have le : score f a (place f t b i.castSucc) ≤ score f a (place f s a i.castSucc) := by
    unfold tag at hl; split at hl
    · omega
    split at hl
    next e => rw [e]
    · omega
  unfold tag; apply ite_eq_left
  rw [inc,inc,Parabola.step_self]
  have := Parabola.strictly (f a) (f b) (fun e => ne (f.injective e))
  have eq : Parabola.energy (f a) = Parabola.energy (f b) := flat _ _
  omega

def layered (flat : ∀ a b, norm (f a) = norm (f b)) (h : ℕ) :
    System (Box D M) (Grid D M h) A h where
  start := start h
  pos := place f
  initial s a := by funext i; apply Fin.ext; simp [place,start,Parabola.offset]
  inj := inj f
  rank := tag f
  exact_pos s a i p := by
    by_cases e : p = place f s a i <;> simp [e,tag]
    split <;> decide
  down s a t b i := by
    by_cases h : tag f s a i.castSucc (place f t b i.castSucc) ≤ 1
    · by_cases hn : b = a
      · subst b
        by_cases eq : s = t
        · subst t; simp [tag]
        have ne : place f t a i.castSucc ≠ place f s a i.castSucc := fun e => eq (inj f a _ e).symm
        have l : score f a (place f t a i.castSucc) < score f a (place f s a i.castSucc) := by
          unfold tag at h; split at h
          · assumption
          simp at h
        unfold tag; rw [inc,inc,ite_eq_left (Nat.add_lt_add_right l _)]
        exact Nat.zero_le _
      rw [off f flat s t a b i hn h]
      exact Nat.zero_le _
    apply le_trans (b := 2) _ (by omega)
    unfold tag; split_ifs <;> omega
  unique s a t b i g e := by
    by_contra hn
    have := off f flat s t a b i hn g.le
    omega
end VeryFaulty.Unit.AB
