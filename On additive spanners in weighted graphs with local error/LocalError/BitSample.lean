import LocalError.BitLaw
namespace LocalError.Bits
open Finset Bernoulli
variable {n t j q m : ℕ}

theorem width_min {b : ℕ} (h : m ≤ 2^b) : width m ≤ b := by
  unfold width
  split
  · exact Nat.zero_le _
  exact (Nat.log2_lt (by omega : m-1 ≠ 0)).mpr (by omega)

theorem width_tape (t n j : ℕ) : width ((t^n)^j) ≤ width t * n * j := by
  apply width_min
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (capacity t) _) _

structure Sample (n t : ℕ) where
  answer : Option (Result (Fin n) t)
  words : ℕ
  bits : ℕ
  charge : ℕ

/-- Outer none means no word encoded a tape. An inner missing label means
the tape was decoded but every available row exceeded the size cap. -/
def sample (n t j k : ℕ) {q : ℕ} (f : Supply ((t^n)^j) q) : Sample n t :=
  let r := read (tapeCode n t j) q f
  let b := width ((t^n)^j) * r.2
  match r.1 with
  | none => ⟨none,r.2,b,b+r.2⟩
  | some tape =>
    let o := sampleTape (List.finRange n) k tape
    ⟨some o,r.2,b,b+r.2+operations o⟩

theorem sample_spec (k : ℕ) (f : Supply ((t^n)^j) q) :
    let o := sample n t j k f
    let e := tapeCode n t j
    o.answer = (read e q f).1.map (sampleTape (List.finRange n) k) ∧
    (o.answer = none ↔ f ∈ exhausted e q) ∧
    o.words = (read e q f).2 ∧ o.words ≤ q ∧ o.bits = bitReads e f ∧
    o.bits ≤ width t * n * j * q ∧
    o.charge ≤ width t * n * j * q + q + (3+(3*n+1)*j) := by
  intro o e
  have hr := read_le e f
  have hb := Nat.mul_le_mul (width_tape t n j) hr
  rw [exhausted_mem]
  unfold o sample
  cases h : (read (tapeCode n t j) q f).1 with
  | none =>
    simp only [e,h,bitReads,Option.map_none,true_and]
    exact ⟨hr,hb,(Nat.add_le_add hb hr).trans (Nat.le_add_right _ _)⟩
  | some tape =>
    have ho := (work (List.finRange n) k tape).2.2.2.2
    rw [List.length_finRange] at ho
    simp only [e,h,bitReads,Option.map_some,true_and,
      reduceCtorEq,iff_self]
    exact ⟨hr,hb,Nat.add_le_add (Nat.add_le_add hb hr) ho⟩

theorem mean_bits (ht : 0 < t) (n j q k : ℕ) :
    (∑ f : Supply ((t^n)^j) q, (sample n t j k f).bits) ≤
      2*(width t * n * j)*Fintype.card (Supply ((t^n)^j) q) := by
  have h := (cost (tapeCode n t j) (by positivity) q).2
  apply le_trans _ (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (width_tape t n j))))
  exact le_of_eq (sum_congr rfl fun f _ => (sample_spec k f).2.2.2.2.1)

end LocalError.Bits
