import FixedStretch.PatchCode
namespace FixedStretch.Transfer
open Finset

def grid (n : ℕ) := n*(n.sqrt+1)
def cap (n u : ℕ) := 1048576*u^10*grid n
def base (h n : ℕ) := 1048576*h*grid n
def tax (A h n m i : ℕ) := (A*h*min m (cap n (2^i)))/(2^i)^11
def bill (A h n m : ℕ) := min m (base h n) + ∑ i ∈ range (n+1), tax A h n m i

theorem grid_size {n : ℕ} (hn : 0 < n) : n^3 ≤ (grid n)^2 ∧ (grid n)^2 ≤ 4*n^3 := by
  have hx : 0 < n.sqrt := Nat.sqrt_pos.mpr hn
  have ht : n ≤ (n.sqrt+1)^2 := by
    simpa [sq] using (Nat.lt_succ_sqrt n).le
  have hu : (n.sqrt+1)^2 ≤ 4*n := by nlinarith [Nat.sqrt_le n]
  unfold grid
  rw [mul_pow,pow_succ n 2]
  exact ⟨Nat.mul_le_mul_left _ ht,(Nat.mul_le_mul_left (n^2) hu).trans_eq (by ring)⟩

theorem geom (K l : ℕ) : (∑ i ∈ range l, K/2^i) ≤ 2*K := by
  induction l generalizing K with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ',pow_zero,Nat.div_one]
    have e (i : ℕ) : K / 2^(i+1) = K/2/2^i := by rw [Nat.div_div_eq_div_mul,pow_succ']
    simp_rw [e]
    have := ih (K/2)
    omega

def multiplier (A : ℕ) := 1048576 + 2*A*1048576

theorem bill_bound (A h n m : ℕ) : bill A h n m ≤ multiplier A*h*grid n := by
  let K := A*h*1048576*grid n
  have ht (i : ℕ) : tax A h n m i ≤ K/2^i := by
    let u := 2^i
    have hu : 0 < u^10 := by unfold u; positivity
    unfold tax
    apply le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left (A*h) (min_le_right _ _)))
    change (A*h*cap n u)/u^11 ≤ K/u
    rw [show A*h*cap n u = u^10*K by unfold cap K;ring,pow_succ u 10,Nat.mul_div_mul_left _ _ hu]
  have hs := (sum_le_sum (s := range (n+1)) (fun i _ => ht i)).trans (geom K (n+1))
  exact (Nat.add_le_add (min_le_right _ (base h n)) hs).trans_eq
    (by unfold base multiplier K; ring)

theorem tax_mono (A h n i : ℕ) {r m : ℕ} (hr : r ≤ m) :
    tax A h n r i ≤ tax A h n m i :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (min_le_min hr le_rfl))

theorem deduct (A h n m r b i : ℕ) (hi : i ≤ n) (hm : m ≤ cap n (2^i)) (hr : r ≤ m)
    (hb : b*(2^i)^11 ≤ A*h*(m-r)) :
    b + bill A h n r ≤ bill A h n m := by
  have ht : b + tax A h n r i ≤ tax A h n m i := by
    unfold tax
    rw [min_eq_left hm,min_eq_left (hr.trans hm)]
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [add_mul]
    have hx := Nat.div_mul_le_self (A*h*r) ((2^i)^11)
    refine (Nat.add_le_add hb hx).trans_eq ?_
    rw [← mul_add,Nat.sub_add_cancel hr]
  have hi' : i ∈ range (n+1) := mem_range.mpr (by omega)
  unfold bill
  rw [← add_sum_erase _ _ hi',← add_sum_erase (range (n+1)) (tax A h n m) hi']
  have hs := sum_le_sum (s := (range (n+1)).erase i) (fun j _ => tax_mono A h n j hr)
  have hm' := min_le_min hr (le_refl (base h n))
  omega

theorem band {n h m : ℕ} (hh : 0 < h) (hm : m ≤ n^2) (hl : base h n < m) :
    ∃ i ≤ n, h ≤ (2^i)^10 ∧ 1024*(2^i)^10*grid n ≤ m ∧ m ≤ cap n (2^i) := by
  have hg : n ≤ grid n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hp : n ≤ (2^n)^10 :=
    Nat.lt_two_pow_self.le.trans (Nat.le_self_pow (by decide) _)
  have hm' : m ≤ cap n (2^n) := by
    rw [sq] at hm
    exact hm.trans (Nat.mul_le_mul (hp.trans (Nat.le_mul_of_pos_left _ (by decide))) hg)
  let e : ∃ j, m ≤ cap n (2^j) := ⟨n,hm'⟩
  let i := Nat.find e
  have ht : m ≤ cap n (2^i) := Nat.find_spec e
  have hu : h ≤ (2^i)^10 := by
    by_contra! h'
    exact hl.not_ge (ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h'.le)))
  refine ⟨i,Nat.find_min' e hm',hu,?_,ht⟩
  by_cases hi : i = 0
  · rw [hi,pow_zero,one_pow]
    exact le_trans (Nat.mul_le_mul_right _ (by omega : 1024*1 ≤ 1048576*h)) hl.le
  have hlo : cap n (2^(i-1)) < m := lt_of_not_ge (Nat.find_min e (m := i-1) (by
    change i-1 < i
    omega))
  apply le_trans _ hlo.le
  rw [show 2^i = 2^(i-1)*2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  unfold cap
  exact le_of_eq (by ring)
end FixedStretch.Transfer
