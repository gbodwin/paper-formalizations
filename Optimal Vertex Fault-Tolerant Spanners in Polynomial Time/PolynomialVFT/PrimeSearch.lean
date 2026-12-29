import PolynomialVFT.Digits

namespace PolynomialVFT
def trial (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => decide (2 ≤ d → p%d ≠ 0))

theorem trial_iff (p : ℕ) : trial p = true ↔ Nat.Prime p := by
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Nat.prime_def_lt',Nat.dvd_iff_mod_eq_zero]
  grind

/-- Each candidate contributes the length of its list of possible divisors.
This charges even trials that could be skipped by short circuiting. -/
def search (m : ℕ) : ℕ × ℕ :=
  let l := (List.range m).map (fun x => x+m+1)
  ((l.find? trial).getD 0, l.sum)

theorem find_prime (m : ℕ) (hm : m ≠ 0) :
    (search m).1.Prime ∧ m < (search m).1 ∧ (search m).1 ≤ 2*m ∧
    (search m).2 ≤ 2*m*m := by
  let l := (List.range m).map (fun x => x+m+1)
  have hl (x) : x ∈ l ↔ m < x ∧ x ≤ 2*m := by
    simp only [l,List.mem_map,List.mem_range]
    constructor
    · rintro ⟨a,ha,rfl⟩
      omega
    · intro hx
      exact ⟨x-m-1,by omega,by omega⟩
  have ht (r : List ℕ) (hr : ∀ x ∈ r, x ≤ 2*m) : r.sum ≤ 2*m*r.length := by
    induction r with
    | nil => simp
    | cons a r ih =>
      rw [List.sum_cons,List.length_cons,mul_add,mul_one,add_comm _ (2*m)]
      exact Nat.add_le_add (hr a (by simp)) (ih (fun x hx => hr x (by simp [hx])))
  have hu := ht l (fun x hx => ((hl x).mp hx).2)
  have he : l.length = m := by simp [l]
  rw [he] at hu
  change (l.find? trial |>.getD 0).Prime ∧ m < (l.find? trial |>.getD 0) ∧
    (l.find? trial |>.getD 0) ≤ 2*m ∧ l.sum ≤ 2*m*m
  cases h : l.find? trial with
  | none =>
    obtain ⟨p,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul m hm
    exact False.elim ((List.find?_eq_none.mp h) p ((hl p).mpr ⟨h1,h2⟩) ((trial_iff p).mpr hp))
  | some p =>
    obtain ⟨h1,h2⟩ := (hl p).mp (List.mem_of_find?_eq_some h)
    exact ⟨(trial_iff p).mp (List.find?_some h),h1,h2,hu⟩

theorem prime_choice (m : ℕ) (hm : m ≠ 0) :
    ∃ p, Nat.Prime p ∧ m < p ∧ p ≤ 2*m ∧ p = (search m).1 := by
  obtain ⟨hp,hl,hu,_⟩ := find_prime m hm
  exact ⟨_,hp,hl,hu,rfl⟩
end PolynomialVFT
