import Spanning.FiniteBankLive

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L k : ℕ} {a : Live (Vertex n)} {B : Banks n L} {A : Type}

theorem bank_prefix (s : Space n L) (m : Represents a.index B) (x : W L) (le : k ≤ L) :
    prefixSum B.mass x k = prefixSum (bank L (weightsAt a.index)) x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : B.mass (enc L k) = bank L (weightsAt a.index) (enc L k) := by
      have i : (enc L k).val = k := exact_enc (smaller s.total (by omega))
      rw [bank,i]
      exact read_back (m k le).2.1
    simp only [prefixSum,ih (by omega),e]

def look (B : Banks n L) (x : ℕ) :=
  out L (prefixSum B.mass (ticket L x) L)

theorem look_eq (s : Space n L) (m : Represents a.index B) (r : Rows a.index n) (x : ℕ) :
    look B x = CPU.header a.index x L := by
  rw [look,bank_prefix s m _ le_rfl]
  exact head_eq s r x

def selectRow (B : Banks n L) (next : ℕ → Meter n A) :=
  let h := look B 0
  Meter.visit (h.steps+2) (Meter.toss h.val.mass fun t =>
    let z := look B t
    Meter.visit (z.steps+2) (next (z.val.bucket.getD 0)))

theorem select_row (s : Space n L) (m : Represents a.index B) (r : Rows a.index n)
    {p q : ℕ → Meter n A} (step : ∀ i < L, Twin (p i) (q i)) :
    Twin (selectRow B p) (chooseRow a L q) := by
  have t := same_choose s r step
  simp only [Register.choose,head_eq s r] at t
  simp only [selectRow,look_eq s m r]
  exact t

end Spanning.Memory.Register
