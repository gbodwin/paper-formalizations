import GraphRegularity.Appendix

open Finset
namespace GraphRegularity.Search
variable {n : ℕ}

abbrev Mask (n : ℕ) := Fin n → Bool
abbrev Pair (n : ℕ) := Cut (Fin n)

def masks : (n : ℕ) → List (Mask n)
  | 0 => [Fin.elim0]
  | n+1 => (masks n).flatMap fun p =>
      [Fin.cons (α := fun _ => Bool) false p, Fin.cons (α := fun _ => Bool) true p]

theorem covers (S : Mask n) : S ∈ masks n := by
  induction n with
  | zero =>
    rw [masks, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [masks,List.mem_flatMap]
    refine ⟨fun i => S i.succ, ih _, ?_⟩
    have he : S = Fin.cons (α := fun _ => Bool) (S 0) (fun i => S i.succ) := by
      funext i
      cases i using Fin.cases <;> simp
    cases h : S 0
    · exact List.mem_cons.mpr (Or.inl (by rw [h] at he; exact he))
    · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (by rw [h] at he; exact he)))

def pairs (n : ℕ) : List (Pair n) :=
  (masks n).flatMap fun p => (masks n).map fun q => (p,q)

theorem pairs_cover (C : Pair n) : C ∈ pairs n :=
  List.mem_flatMap.mpr ⟨C.1,covers _,List.mem_map.mpr ⟨C.2,covers _,rfl⟩⟩

theorem size (n : ℕ) : (pairs n).length = 4^n := by
  have aux {α β : Type} (l : List α) (f : α → List β) (k : ℕ) (h : ∀ a, (f a).length = k) :
      (l.flatMap f).length = l.length * k := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih,h,add_mul,add_comm]
  have hm : ∀ m, (masks m).length = 2^m := by
    intro m
    induction m with
    | zero => simp [masks]
    | succ m ih =>
      rw [masks,aux _ _ 2 (by simp),ih,pow_succ]
  rw [pairs,aux _ _ (2^n) (by simp [hm]),hm,← mul_pow]
  rfl

def den (d : Fin n → ℚ) (C : Pair n) : ℚ :=
  (∑ i, if C.1 i then d i else 0) * (∑ i, if C.2 i then d i else 0)

def num (A : Fin n × Fin n → ℚ) (C : Pair n) : ℚ :=
  ∑ p, if inside C p then A p else 0

def key (a : Pair n → ℚ) (d : Fin n → ℚ) (C : Pair n) := a C * |a C| / den d C

def scan (a : Pair n → ℚ) (d : Fin n → ℚ) (init : Pair n) : List (Pair n) → Pair n
  | [] => init
  | C::l =>
    let D := scan a d init l
    if 0 < den d C ∧ key a d D < key a d C then C else D

def solve (a : Pair n → ℚ) (d : Fin n → ℚ) :=
  scan a d (fun _ => true,fun _ => true) (pairs n)

theorem scan_spec (a : Pair n → ℚ) (d : Fin n → ℚ) (init : Pair n) (h : 0 < den d init)
    (l : List (Pair n)) :
    0 < den d (scan a d init l) ∧
    ∀ C ∈ l, 0 < den d C → key a d C ≤ key a d (scan a d init l) := by
  induction l with
  | nil => simp [scan,h]
  | cons C l ih =>
    rw [scan]
    split
    next hs =>
      refine ⟨hs.1,fun D hD hd => ?_⟩
      rcases List.mem_cons.mp hD with rfl|ht
      · exact le_rfl
      · exact (ih.2 D ht hd).trans hs.2.le
    next hs =>
      refine ⟨ih.1,fun D hD hd => ?_⟩
      rcases List.mem_cons.mp hD with rfl|ht
      · exact le_of_not_gt (fun he => hs ⟨hd,he⟩)
      · exact ih.2 D ht hd

noncomputable def ratio (a : Pair n → ℚ) (d : Fin n → ℚ) (C : Pair n) : ℝ :=
  (a C : ℝ) / Real.sqrt (den d C)

theorem key_eq (a : Pair n → ℚ) (d : Fin n → ℚ) (C : Pair n) (h : 0 < den d C) :
    (key a d C : ℝ) = ratio a d C * |ratio a d C| := by
  have hh : 0 < (den d C : ℝ) := by exact_mod_cast h
  rw [key, Rat.cast_div,Rat.cast_mul,Rat.cast_abs,ratio,abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _),div_mul_div_comm,← sq,Real.sq_sqrt hh.le]

theorem exact_search (a : Pair n → ℚ) (d : Fin n → ℚ) (h : 0 < ∑ i, d i) :
    0 < den d (solve a d) ∧
    ∀ C, 0 < den d C → ratio a d C ≤ ratio a d (solve a d) := by
  have hi : 0 < den d (fun _ => true,fun _ => true) := by
    simpa [den] using mul_pos h h
  have hs := scan_spec a d _ hi (pairs n)
  refine ⟨hs.1,fun C hC => ?_⟩
  have hk : (key a d C : ℝ) ≤ key a d (solve a d) :=
    Rat.cast_le.mpr (hs.2 C (pairs_cover C) hC)
  rw [key_eq a d C hC,key_eq a d (solve a d) hs.1] at hk
  generalize ratio a d C = x, ratio a d (solve a d) = y at hk ⊢
  by_contra! hn
  rcases le_total 0 y with hy|hy
  · rw [abs_of_pos (hy.trans_lt hn),abs_of_nonneg hy] at hk
    nlinarith
  · rw [abs_of_nonpos hy] at hk
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx] at hk
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn.ne)]
    · rw [abs_of_nonpos hx] at hk
      nlinarith

theorem as_printed (A : Fin n × Fin n → ℚ) (d : Fin n → ℚ) (C : Pair n) :
    ratio (num A) d C = rect (fun p => (A p : ℝ)) C /
      Real.sqrt (Appendix.vol (fun i => (d i : ℝ)) C.1 *
        Appendix.vol (fun i => (d i : ℝ)) C.2) := by
  simp [ratio,rect,Appendix.vol,num,den,apply_ite Rat.cast]

end GraphRegularity.Search
