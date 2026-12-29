import Additive.Box
namespace AdditiveLB.Box
open Finset

def digits (b : ℕ) : {d : ℕ} → (Fin d → ℕ) → ℕ → ℕ
  | 0, _, x => x
  | _+1, a, x => a 0 + b*digits b (fun i ↦ a i.succ) x

variable {d k m : ℕ}

theorem digits_size {b y : ℕ} (hb : 0 < b) (a : Fin d → ℕ) (x : ℕ)
    (ha : ∀ i, a i < b) (hx : 0 < x) (hy : x < y) :
    0 < digits b a x ∧ digits b a x < b^d*y := by
  induction d with
  | zero => simpa [digits] using And.intro hx hy
  | succ d ih =>
    obtain ⟨l,u⟩ := ih (fun i ↦ a i.succ) (fun i ↦ ha i.succ)
    rw [digits,pow_succ',mul_assoc]
    have p := Nat.mul_pos hb l
    have t := Nat.mul_le_mul_left b u
    rw [Nat.mul_succ] at t
    have := ha 0
    omega

theorem decode {b : ℕ} (hb : 0 < b) (a c : Fin d → ℕ) (x y : ℕ)
    (ha : ∀ i, a i < b) (hc : ∀ i, c i < b)
    (h : digits b a x = digits b c y) : a = c ∧ x = y := by
  induction d with
  | zero => exact ⟨Subsingleton.elim _ _,h⟩
  | succ d ih =>
    rw [digits,digits] at h
    have t := congrArg (· % b) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (ha 0),Nat.mod_eq_of_lt (hc 0)] at t
    rw [t] at h
    obtain ⟨u,v⟩ := ih (fun i ↦ a i.succ) (fun i ↦ c i.succ) (fun i ↦ ha i.succ)
      (fun i ↦ hc i.succ) (Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h))
    refine ⟨?_,v⟩
    funext i
    exact Fin.cases t (fun j ↦ congrFun u j) i

theorem digits_sum (b : ℕ) (a : Fin k → Fin d → ℕ) (x : Fin k → ℕ) :
    (∑ i, digits b (a i) (x i)) = digits b (fun j ↦ ∑ i, a i j) (∑ i, x i) := by
  induction d with
  | zero => simp [digits]
  | succ d ih =>
    simp only [digits, sum_add_distrib,← mul_sum]
    rw [ih (fun i j ↦ a i j.succ)]

def number (k : ℕ) (a : Dir d m) := digits (k*m) (fun j ↦ (a j).val) (rise a)

theorem no_carry (hk : 0 < k) (a : Fin k → Fin m) : ∑ i, (a i).val < k*m := by
  have h := sum_lt_sum (s := univ) (f := fun i ↦ (a i).val) (g := fun _ ↦ m)
    (fun i _ ↦ (a i).isLt.le) ⟨⟨0,hk⟩,mem_univ _,(a _).isLt⟩
  simpa using h

theorem average (hk : 0 < k) (hm : 0 < m) (a : Dir d m) (v : Fin k → Dir d m)
    (h : (∑ i, number k (v i)) = k*number k a) : ∀ i, v i = a := by
  have e : (∑ i, number k (v i)) = ∑ _ : Fin k, number k a := by simpa using h
  unfold number at e
  rw [digits_sum,digits_sum] at e
  obtain ⟨horizontal,vertical⟩ := decode (Nat.mul_pos hk hm) _ _ _ _
    (fun j ↦ no_carry hk (fun i ↦ v i j)) (fun j ↦ no_carry hk (fun _ ↦ a j)) e
  have equal : ∑ i, inc a (v i) = ∑ _ : Fin k, inc a a := by
    unfold inc
    rw [sum_add_distrib,sum_add_distrib,vertical,sum_comm (s := (univ : Finset (Fin k))),
      sum_comm (s := (univ : Finset (Fin k))) (t := (univ : Finset (Fin d)))]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [← mul_sum,← mul_sum]
    exact congrArg (2*(a j).val * ·) (congrFun horizontal j)
  intro i
  exact (expose a (v i)).2 ((sum_eq_sum_iff_of_le
    (fun j _ ↦ (expose a (v j)).1)).mp equal i (mem_univ _))

theorem number_inj (hk : 0 < k) (hm : 0 < m) :
    Function.Injective (number (d := d) (m := m) k) := by
  intro a b e
  exact average hk hm b (fun _ ↦ a) (by simp [e]) ⟨0,hk⟩

end AdditiveLB.Box
