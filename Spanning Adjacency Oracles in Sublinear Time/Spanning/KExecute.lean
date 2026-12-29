import Spanning.KUpper

namespace Spanning.CertRead
open Memory
variable {A : Type} {L t d : ℕ} {p : Op L A}

abbrev BlockTape (L d : ℕ) := Fin d → Block L

def spend (t : ℕ) (q : CPU.Task (Option A)) : CPU.Task (Option A) :=
  ⟨q.val,t+q.steps⟩

def Op.execute : Op L A → {d : ℕ} → BlockTape L d → CPU.Task (Option A)
| .finish a, _, _ => ⟨some a,0⟩
| .fail, _, _ => ⟨none,0⟩
| .pay t p, _, z => spend t (p.execute z)
| .flip _, 0, _ => ⟨none,0⟩
| .flip f, _+1, z => spend (coinCost L) ((f (z 0)).execute fun i => z i.succ)

theorem spent (h : FitsTime L A p t) (z : BlockTape L d) : (p.execute z).steps ≤ t := by
  induction h generalizing d with
  | finish => simp [Op.execute]
  | fail => simp [Op.execute]
  | pay _ ih => exact Nat.add_le_add_left (ih z) _
  | flip _ ih =>
    cases d with
    | zero => exact Nat.zero_le _
    | succ d => exact Nat.add_le_add_left (ih (z 0) (fun i : Fin d => z i.succ)) _
  | weaken _ le ih => exact (ih z).trans le

def chargeBits (L t : ℕ) := coinCost L * (t / coinCost L)

theorem block_tape_size (L t : ℕ) :
    chargeBits L t ≤ t ∧ Fintype.card (BlockTape L (t/coinCost L)) = 2^chargeBits L t := by
  refine ⟨Nat.mul_div_le ..,?_⟩
  unfold BlockTape chargeBits
  rw [Fintype.card_fun,Fintype.card_fin,block_card,pow_mul]

end Spanning.CertRead
