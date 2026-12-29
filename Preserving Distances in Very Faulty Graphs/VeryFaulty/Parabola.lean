import VeryFaulty.TrackGap
namespace VeryFaulty.Unit.Parabola
open Finset Tracks

abbrev Dir (D M : ℕ) := Fin D → Fin M
abbrev Start (D M : ℕ) := Dir D M × Fin (D*M^2)
abbrev Place (D M h : ℕ) := (Fin D → Fin ((h+1)*M)) × Fin ((h+1)*(D*M^2))
variable {D M h : ℕ}
def energy (a : Dir D M) := ∑ j, (a j).val^2
theorem bound (a : Dir D M) : energy a ≤ D*M^2 := by
  apply (sum_le_sum (s := univ) (fun j _ => Nat.pow_le_pow_left (a j).isLt.le 2)).trans
  simp

def offset {n : ℕ} (s : Fin n) (b : ℕ) (hb : b ≤ n) (i : Fin (h+1)) :
    Fin ((h+1)*n) :=
  ⟨s.val+i.val*b,by
    rw [Nat.succ_mul]
    have := Nat.mul_le_mul (by omega : i.val ≤ h) hb
    omega⟩

def origin (h : ℕ) (s : Start D M) : Place D M h :=
  (fun j => offset (s.1 j) 0 (Nat.zero_le _) 0, offset s.2 0 (Nat.zero_le _) 0)

def pos (s : Start D M) (a : Dir D M) (i : Fin (h+1)) : Place D M h :=
  (fun j => offset (s.1 j) (a j).val (a j).isLt.le i,
    offset s.2 (energy a) (bound a) i)

theorem at_zero (s : Start D M) (a : Dir D M) : pos s a (0 : Fin (h+1)) = origin h s := by
  apply Prod.ext
  · funext j; apply Fin.ext; simp [pos,origin,offset]
  · apply Fin.ext; simp [pos,origin,offset]

theorem inj (a : Dir D M) (i : Fin (h+1)) : Function.Injective (fun s => pos s a i) := by
  intro s t e
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  apply Prod.ext
  · funext j
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val (congrFun e₁ j)))
  · exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val e₂))

def dot (a : Dir D M) (p : Place D M h) := ∑ j, 2*(a j).val*(p.1 j).val
def step (a b : Dir D M) := ∑ j, 2*(a j).val*(b j).val

theorem strictly (a b : Dir D M) (hn : b ≠ a) : step a b < energy a + energy b := by
  unfold step energy
  rw [← sum_add_distrib]
  apply sum_lt_sum
  · intro j _
    nlinarith [sq_nonneg ((a j).val - (b j).val : ℤ)]
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    refine ⟨j,mem_univ _,?_⟩
    have hh : (b j).val ≠ (a j).val := fun h => hj (Fin.ext h)
    rcases lt_or_gt_of_ne hh with h|h <;> nlinarith

theorem step_self (a : Dir D M) : step a a = energy a + energy a := by
  unfold step energy; rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem dot_inc (t : Start D M) (a b : Dir D M) (i : Fin h) :
    dot a (pos t b i.succ) = dot a (pos t b i.castSucc) + step a b := by
  unfold dot step; rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [pos,offset,Fin.val_succ,Fin.val_castSucc]; ring

theorem square_inc (t : Start D M) (b : Dir D M) (i : Fin h) :
    (pos t b i.succ).2.val = (pos t b i.castSucc).2.val + energy b := by
  simp only [pos,offset,Fin.val_succ,Fin.val_castSucc]; ring

def rank (s : Start D M) (a : Dir D M) (i : Fin (h+1)) (p : Place D M h) :=
  if dot a p + (pos s a i).2.val < dot a (pos s a i) + p.2.val then 0
  else if p = pos s a i then 1 else 2

theorem exact_pos (s : Start D M) (a : Dir D M) (i : Fin (h+1)) (p : Place D M h) :
    rank s a i p = 1 ↔ p = pos s a i := by
  by_cases he : p = pos s a i <;> simp [he,rank]
  split <;> decide

theorem off (s : Start D M) (a : Dir D M) (t : Start D M) (b : Dir D M) (i : Fin h)
    (hn : b ≠ a) (hl : rank s a i.castSucc (pos t b i.castSucc) ≤ 1) :
    rank s a i.succ (pos t b i.succ) = 0 := by
  have le : dot a (pos t b i.castSucc) + (pos s a i.castSucc).2.val ≤
      dot a (pos s a i.castSucc) + (pos t b i.castSucc).2.val := by
    unfold rank at hl
    split at hl
    · omega
    split at hl
    next e => rw [e]
    · omega
  unfold rank
  apply ite_eq_left
  rw [dot_inc,dot_inc,square_inc,square_inc,step_self]
  have := strictly a b hn
  omega

def tracks (D M h : ℕ) : System (Start D M) (Place D M h) (Dir D M) h where
  start := origin h
  pos := pos
  initial := at_zero
  inj := inj
  rank := rank
  exact_pos := exact_pos
  down s a t b i := by
    by_cases h : rank s a i.castSucc (pos t b i.castSucc) ≤ 1
    · by_cases hn : b = a
      · subst b
        by_cases eq : s = t
        · subst t; simp [rank]
        have ne : pos t a i.castSucc ≠ pos s a i.castSucc := fun e => eq (inj a _ e).symm
        have l : dot a (pos t a i.castSucc) + (pos s a i.castSucc).2.val <
            dot a (pos s a i.castSucc) + (pos t a i.castSucc).2.val := by
          unfold rank at h; split at h
          · assumption
          simp at h
        have l' : dot a (pos t a i.succ) + (pos s a i.succ).2.val <
            dot a (pos s a i.succ) + (pos t a i.succ).2.val := by
          rw [dot_inc,dot_inc,square_inc,square_inc]; omega
        simp [rank,l']
      rw [off s a t b i hn h]
      exact Nat.zero_le _
    apply le_trans (b := 2) _ (by omega)
    unfold rank; split_ifs <;> omega
  unique s a t b i g e := by
    by_contra hn
    have := off s a t b i hn g.le
    omega
end VeryFaulty.Unit.Parabola
