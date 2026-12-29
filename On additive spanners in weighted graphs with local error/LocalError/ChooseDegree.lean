import LocalError.MeterSeed
namespace LocalError.Finish
open SimpleGraph Finset Network Ordered

def power (six : Bool) : ℕ := if six then 4 else 3
def root (k n : ℕ) := (chooseMin id ((List.range (n+1)).filter fun i => decide (n ≤ i^k))).getD 0

theorem root_spec {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    0 < root k n ∧ root k n ≤ n ∧ n ≤ (root k n)^k ∧ (root k n)^k ≤ 2^k*n := by
  let L := (List.range (n+1)).filter fun i => decide (n ≤ i^k)
  have mem (i) : i ∈ L ↔ i ≤ n ∧ n ≤ i^k := by simp [L]
  have hm : n ∈ L := (mem n).mpr ⟨le_rfl,by simpa using Nat.pow_le_pow_right hn (show 1 ≤ k from hk)⟩
  unfold root
  cases h : chooseMin id L with
  | none => rw [(empty_iff ..).mp h] at hm; contradiction
  | some r =>
    obtain ⟨hl,l,a,he,_⟩ := first_min _ _ h
    obtain ⟨h1,h2⟩ := (mem r).mp (by rw [he];simp)
    have hr : 0 < r := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0,zero_pow hk.ne'] at h2
      omega
    have low (i) (hi : n ≤ i^k) : r ≤ i := by
      by_cases hu : i ≤ n
      · exact hl i ((mem i).mpr ⟨hu,hi⟩)
      omega
    obtain ⟨s,_,hs,hs'⟩ := rounding n k hk hn
    exact ⟨hr,h1,h2,(Nat.pow_le_pow_left (low s hs) _).trans hs'⟩

def width (six : Bool) (n d : ℕ) := n/(scale six d*d)
def factor (R : ℕ) := 3+72*(R+1)

theorem combine {n p a d R : ℕ} {six : Bool} (hd : 0 < d) (h : p ≤ d^power six)
    (hb : let m := width six n d
          let M := scale six d*(m+1)
          M*a ≤ M*(n*d+p*(2*m))+72*(n*(n*(R+1)))) :
    a ≤ factor R*n*d := by
  let s := scale six d
  have hs : 0 < s := by cases six <;> simp [s,scale,hd]
  have eq : d^power six = s*d*d := by cases six <;> simp [s,power,scale] <;> ring
  let m := n/(s*d)
  let M := s*(m+1)
  have h0 : n ≤ s*d*(m+1) := (Nat.lt_mul_div_succ n (by positivity : 0 < s*d)).le
  have h1 : p*(2*m) ≤ 2*n*d := by
    calc
      _ ≤ d^power six*(2*m) := Nat.mul_le_mul_right _ h
      _ = 2*(s*d*m)*d := by rw [eq];ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_div_le n _))
  have h2 : 72*(n*(n*(R+1))) ≤ M*(72*(R+1)*n*d) := by
    calc
      _ ≤ 72*(n*(s*d*(m+1)*(R+1))) := by gcongr
      _ = _ := by unfold M; ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < M by unfold M; positivity)
  apply hb.trans
  calc
    _ ≤ M*(n*d+2*n*d) + M*(72*(R+1)*n*d) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _)) h2
    _ = _ := by unfold factor;ring

end LocalError.Finish
