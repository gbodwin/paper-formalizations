import SubsetFT.Decay
namespace SubsetFT.Uniform
variable {n m L d r K : Nat}

/-- The exceptional outcomes are contained in a list of mass at most 1/K.
Counting repetitions or unused entries here only weakens the bound. -/
def Likely (n m K : Nat) (P : Hit.V n → Prop) :=
  m ≤ n ∧ ∃ E : Hit.Family n, K*E.length ≤ bin n m ∧
    ∀ R, R ∈ draws (List.finRange n) m → R ∉ E → P R

theorem Likely.imp {P Q : Hit.V n → Prop} (h : Likely n m K P)
    (sub : ∀ R, R ∈ draws (List.finRange n) m → P R → Q R) : Likely n m K Q := by
  obtain ⟨a,E,b,p⟩ := h
  exact ⟨a,E,b,fun R e f => sub R e (p R e f)⟩

def Hits (D : Hit.Family n) (R : Hit.V n) :=
  ∀ X, X ∈ D → ∃ x, x ∈ R ∧ x ∈ X

theorem complement (X : Hit.V n) (nd : X.Nodup) :
    ((List.finRange n).filter (fun x => decide (x ∉ X))).length + X.length ≤ n := by
  have count : ∀ U : Hit.V n,
      (U.filter (fun x => decide (x ∉ X))).length +
        (U.filter (fun x => decide (x ∈ X))).length = U.length := by
    intro U
    induction U with
    | nil => simp
    | cons x U ih =>
      by_cases e : x ∈ X <;> simp only [List.filter_cons,e,not_true_eq_false,
        not_false_eq_true,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false,
        List.length_cons] <;> omega
  have small := nd.length_le_of_subset
    (l₂ := (List.finRange n).filter (fun x => decide (x ∈ X)))
    (fun x h => List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true h⟩)
  have z := count (List.finRange n)
  rw [List.length_finRange] at z
  omega

theorem exceptions (hn : 0 < n) (le : m ≤ n) (budget : n ≤ r*m) (d : Nat)
    (D : Hit.Family n) (large : Hit.Large D (d*r)) :
    ∃ E : Hit.Family n, 2^d*E.length ≤ D.length*bin n m ∧
      ∀ R, R ∈ draws (List.finRange n) m → R ∉ E → Hits D R := by
  induction D with
  | nil => exact ⟨[],by simp,by simp [Hits]⟩
  | cons X D ih =>
    obtain ⟨nd,h⟩ := large X List.mem_cons_self
    obtain ⟨E,l,q⟩ := ih (fun Y y => large _ (List.mem_cons_of_mem _ y))
    let U := List.finRange n
    let p := fun x => decide (x ∉ X)
    let M := (draws U m).filter (fun R => R.all p)
    have lim := complement X nd
    have ct : 2^d*M.length ≤ bin n m := by
      unfold M
      rw [retain,total]
      apply Nat.le_trans _ (decay hn le budget d (by omega))
      exact Nat.mul_le_mul_left _ (mono (show (U.filter p).length ≤ n-d*r by
        unfold U p; omega) m)
    refine ⟨E ++ M,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.mul_add,Nat.succ_mul]
      exact Nat.add_le_add l ct
    intro R e good Y memY
    rcases List.mem_cons.mp memY with rfl|y
    · apply Classical.byContradiction
      intro bad
      exact good (List.mem_append_right _ (List.mem_filter.mpr ⟨e,List.all_eq_true.mpr
        (fun x z => decide_eq_true (fun j => bad ⟨x,z,j⟩))⟩))
    exact q R e (fun z => good (List.mem_append_left _ z)) Y y

theorem hit (hn : 0 < n) (le : m ≤ n) (D : Hit.Family n) (large : Hit.Large D L)
    (size : K*D.length ≤ 2^d) (pos : 0 < L)
    (budget : m = n ∨ ∃ r, n ≤ r*m ∧ d*r ≤ L) :
    Likely n m K (Hits D) := by
  rcases budget with rfl|⟨r,b,b'⟩
  · refine ⟨le,[],by simp,?_⟩
    intro R e _ X x
    obtain ⟨s,l⟩ := mem.mp e
    have eq := s.eq_of_length (by rw [List.length_finRange,l])
    obtain ⟨z,h⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le pos (large X x).2)
    exact ⟨z,by rw [eq];exact List.mem_finRange _,h⟩
  obtain ⟨E,lim,p⟩ := exceptions hn le b d D
    (fun X x => ⟨(large X x).1,Nat.le_trans b' (large X x).2⟩)
  refine ⟨le,E,?_,p⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0 < 2 by decide) (n := d))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ lim)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ size
end SubsetFT.Uniform
