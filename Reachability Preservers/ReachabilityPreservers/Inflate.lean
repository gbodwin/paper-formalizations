import ReachabilityPreservers.TreeChoice
namespace ReachabilityPreservers.MDGC
open Finset
variable {V : Type*} [LinearOrder V] {h : ℕ} {t : Tree V} {G A : Graph V} {r : V}

def inflate (b : ℚ) : Tree V → Tree V
  | .nil => .nil
  | .leaf g => .leaf g
  | .gate E q a => .gate E (min 1 (b*q)) (inflate (max 1 (b*q)) a)
  | .fork a c => .fork (inflate b a) (inflate b c)

theorem inflate_sound (ok : Sound G r A t) (b : ℚ) : Sound G r A (inflate b t) := by
  induction t generalizing A b with
  | nil | leaf => exact ok
  | gate E q a ih => exact ⟨ok.1,ih ok.2 _⟩
  | fork a c ia ic => exact ⟨ia ok.1 b,ic ok.2 b⟩

omit [LinearOrder V] in
theorem inflate_size (b : ℚ) (t : Tree V) : size (inflate b t) = size t := by
  induction t generalizing b <;> simp_all [inflate,size]

omit [LinearOrder V] in
theorem inflate_valid (ok : Valid h t) {b : ℚ} (l : 1 ≤ b) :
    Valid h (inflate b t) ∧ cost (inflate b t) ≤ b*cost t := by
  induction t generalizing h b with
  | nil | leaf => exact ⟨trivial,by simp [cost,inflate]⟩
  | gate E q a ih =>
    cases h with
    | zero => exact (show False from ok).elim
    | succ h =>
      obtain ⟨u,_,m⟩ := ok
      have w := mul_nonneg (zero_le_one.trans l) u
      obtain ⟨x,y⟩ := ih m (le_max_left 1 (b*q))
      refine ⟨⟨le_min zero_le_one w,min_le_left _ _,x⟩,?_⟩
      rw [inflate,cost,cost]
      rcases le_total 1 (b*q) with z|z
      · rw [min_eq_left z,max_eq_right z] at *
        linarith [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α := ℚ) E.card)]
      rw [min_eq_right z,max_eq_left z]
      rw [max_eq_left z,one_mul] at y
      linarith [mul_le_mul_of_nonneg_left y w]
  | fork a c ia ic =>
    obtain ⟨x,y⟩ := ia ok.1 l
    obtain ⟨z,u⟩ := ic ok.2 l
    refine ⟨⟨x,z⟩,?_⟩
    rw [inflate,cost,cost,mul_add]
    exact add_le_add y u

theorem boost (ok : Valid h t) (g : Label V) {b : ℚ} (l : 1 ≤ b) :
    min 1 (b*mass g t) ≤ mass g (inflate b t) := by
  induction t generalizing h b with
  | nil => simp [mass,inflate]
  | leaf y => by_cases e : g = y <;> simp [mass,inflate,e]
  | gate E q a ih =>
    cases h with
    | zero => exact (show False from ok).elim
    | succ h =>
      obtain ⟨u,_,m⟩ := ok
      rw [inflate,mass,mass,← mul_assoc]
      rcases le_total 1 (b*q) with z|z
      · rw [min_eq_left z,max_eq_right z,one_mul]
        exact ih m z
      rw [min_eq_right z,max_eq_left z]
      have v := ih m (le_refl (1:ℚ))
      rw [one_mul,min_eq_right (range_spec m g).2.1] at v
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left v (mul_nonneg (by linarith) u))
  | fork a c ia ic =>
    rw [inflate,mass,mass]
    refine le_min (min_le_left _ _) ?_
    have y := (range_spec (inflate_valid ok.1 l).1 g).1
    have z := (range_spec (inflate_valid ok.2 l).1 g).1
    rcases le_min_iff.mp (le_refl (min 1 (b*min 1 (mass g a+mass g c)))) with ⟨u,v⟩
    have w := v.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (zero_le_one.trans l))
    have x := ia ok.1 l
    have f := ic ok.2 l
    rcases min_le_iff.mp x with m|m
    · linarith
    rcases min_le_iff.mp f with n|n <;> linarith

def copies (t : Tree V) : ℕ → Tree V
  | 0 => .nil
  | m+1 => .fork t (copies t m)

theorem copies_sound (ok : Sound G r A t) (m : ℕ) : Sound G r A (copies t m) := by
  induction m with
  | zero => trivial
  | succ m ih => exact ⟨ok,ih⟩

omit [LinearOrder V] in
theorem copy_stat (t : Tree V) (m : ℕ) :
    cost (copies t m) = m*cost t ∧ size (copies t m) = m*(size t+1)+1 := by
  induction m with
  | zero => simp [copies,cost,size]
  | succ m ih => rw [copies,cost,size,ih.1,ih.2,Nat.cast_succ,Nat.succ_mul];constructor <;> ring

theorem amplified (ok : Valid h t) (g : Label V) (full : 1 ≤ mass g t) :
    3/4 ≤ hit g (copies t (4*(h+1))) := by
  obtain ⟨_,_,x,y⟩ := range_spec ok g
  have est (m : ℕ) : (1+(m:ℚ)*hit g t)*(1-hit g (copies t m)) ≤ 1 := by
    induction m with
    | zero => simp [copies,hit]
    | succ m ih =>
      rw [copies,hit,Nat.cast_succ]
      have z : 0 ≤ 1-hit g (copies t m) := by
        apply sub_nonneg.mpr
        apply (range_spec (h := h) _ g).2.2.2
        clear ih
        induction m with
        | zero => trivial
        | succ m j => exact ⟨ok,j⟩
      have a : 0 ≤ ((m:ℚ)+1)*hit g t^2*(1-hit g (copies t m)) :=
        mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) z
      linarith
  have l := odds ok g
  have q : 1 ≤ (h+1:ℚ)*hit g t := by
    linarith [mul_le_mul_of_nonneg_right full (sub_nonneg.mpr y)]
  have m := est (4*(h+1))
  push_cast at m
  by_contra! bad
  linarith [mul_le_mul_of_nonneg_right q (show 0 ≤ 1-hit g (copies t (4*(h+1))) by linarith)]
end ReachabilityPreservers.MDGC
