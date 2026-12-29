prelude
import Joint46
namespace Bits46
open JointCover
variable {I X A : Type} [DecidableEq A]

/-- Value, place factor, arithmetic count. One multiplication, one addition. -/
def encode : List Bool → Nat × Nat × Nat
  | [] => (0,1,0)
  | b::bs =>
    let r := encode bs
    ((if b then r.2.1 else 0) + r.1,r.2.1*2,r.2.2+2)

theorem code (bs : List Bool) :
    encode bs = (number bs.length bs,2^bs.length,2*bs.length) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [encode,ih,List.length_cons,number,Nat.pow_succ,Nat.mul_succ]
    rfl

def choose (m : Nat) : List (List Bool) → Option Nat × Nat
  | [] => (none,0)
  | bs::ts =>
    let e := encode bs
    if e.1 < m then (some e.1,e.2.2+1) else
      let x := choose m ts
      (x.1,e.2.2+1+x.2)

theorem faithful (m k : Nat) {t : List (List Bool)} (ht : t ∈ tapes (bits m) k) :
    (choose m t).1 = trial m t ∧ (choose m t).2 ≤ k*(2*bits m+1) := by
  induction k generalizing t with
  | zero =>
    simp [tapes] at ht
    subst t
    simp [choose,trial]
  | succ k ih =>
    obtain ⟨bs,hbs,h⟩ := List.mem_flatMap.mp ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    have hh := ih hs
    rw [choose,code,width hbs,trial,Nat.succ_mul k]
    split
    · exact ⟨rfl,Nat.le_add_left _ _⟩
    · refine ⟨hh.1,?_⟩; dsimp only; omega

/-- Arithmetic ledger for prepared rows and a supplied fair tape.
    First pass sums and product. Second pass sums, div, mod, scan and subtract.
    Each visited scan record is charged two operations even at an early hit. -/
def driver (d : I) (p : A → Row I) (xs : List A) (g : (A → I) → X) (z : X)
    (t : List (List Bool)) :=
  let r := choose (space p xs) t
  let pre := r.2 + records p xs + xs.length
  match r.1 with
  | none => (z,pre)
  | some i =>
    let u := unpack d p xs i
    (g u.1,pre + records p xs + 2*xs.length + 2*u.2)

theorem driver_ok (d : I) (p : A → Row I) (xs : List A) (g : (A → I) → X) (z : X)
    (k : Nat) {t : List (List Bool)} (ht : t ∈ tapes (bits (space p xs)) k) :
    (driver d p xs g z t).1 = sample d p xs g z t ∧
    (driver d p xs g z t).2 ≤ k*(2*bits (space p xs)+1) + 4*records p xs + 3*xs.length := by
  have h := faithful _ k ht
  unfold driver sample
  dsimp only
  rw [← h.1]
  cases (choose (space p xs) t).1
  · refine ⟨rfl,?_⟩
    dsimp only
    omega
  · next i =>
      refine ⟨rfl,?_⟩
      dsimp only
      have := work p xs d i
      omega

theorem ledger (d : I) (p : A → Row I) (xs : List A) (g : (A → I) → X) (z : X)
    (k b s : Nat) (h : ∀ a ∈ xs, (p a).length ≤ s ∧ base (p a) ≤ 2^b)
    {t : List (List Bool)} (ht : t ∈ tapes (bits (space p xs)) k) :
    (driver d p xs g z t).2 ≤ 2*(k*(xs.length*b+1)) + k + 4*(xs.length*s) + 3*xs.length := by
  have hr : records p xs ≤ xs.length*s :=
    Nat.le_trans (mono (z := fun _ => s) (fun a ha => (h a ha).1)) (Nat.le_of_eq (mconst _ _))
  have hb := (tape_bound (fun a ha => (h a ha).2) ht).2
  rw [(count_bits ht).2] at hb
  apply Nat.le_trans (driver_ok d p xs g z k ht).2
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm k 2]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hb) _) (Nat.mul_le_mul_left 4 hr)) _

end Bits46
