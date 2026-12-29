import Spanning.FiniteHeader

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L k : ℕ} {a : Live (Vertex n)} {A : Type}

/-- Extending a ticket to arbitrary naturals is used for equality of
whole probe trees. On legal branches the ticket already fits. -/
def ticket (L x : ℕ) := enc L (min x (2^Bounds.width L-1))

theorem ticket_le (L x : ℕ) {y : ℕ} (h : Fits L y) : y ≤ (ticket L x).val ↔ y ≤ x := by
  have p := Nat.two_pow_pos (Bounds.width L)
  unfold Fits at h
  rw [ticket,exact_enc (show Fits L (min x (2^Bounds.width L-1)) by unfold Fits; omega)]
  omega

theorem ticket_exact {x : ℕ} (h : Fits L x) : (ticket L x).val = x := by
  rw [ticket,min_eq_left (Nat.le_sub_one_of_lt h),exact_enc h]

theorem scan_agree (s : Space n L) (r : Rows a.index n) (x : ℕ) (le : k ≤ L) :
    scan (weightsAt a.index) (ticket L x).val k = scan (weightsAt a.index) x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have b : k ≤ L := by omega
    have z : Fits L (scan (weightsAt a.index) x k).mass := by
      rw [scan_eq]
      exact smaller s.headers ((mass_cap r _).trans (Nat.mul_le_mul_right _ b))
    simp only [scan,ih b,ticket_le L x z]

def head (a : Live (Vertex n)) (x L : ℕ) :=
  out L (prefixSum (bank L (weightsAt a.index)) (ticket L x) L)

theorem head_eq (s : Space n L) (r : Rows a.index n) (x : ℕ) :
    head a x L = CPU.header a.index x L := by
  rw [head,header_eq s r _ le_rfl]
  apply task_ext
  · rw [(header_spec ..).1,(header_spec ..).1,scan_agree s r _ le_rfl]
  · rw [(header_spec ..).2,(header_spec ..).2]

def choose (a : Live (Vertex n)) (L : ℕ) (next : ℕ → Meter n A) :=
  let h := head a 0 L
  Meter.visit (h.steps+2) (Meter.toss h.val.mass fun t =>
    let z := head a t L
    Meter.visit (z.steps+2) (next (z.val.bucket.getD 0)))

theorem choose_eq (s : Space n L) (r : Rows a.index n) (next : ℕ → Meter n A) :
    Register.choose a L next = chooseRow a L next := by
  simp only [Register.choose,chooseRow,head_eq s r]

end Spanning.Memory.Register
