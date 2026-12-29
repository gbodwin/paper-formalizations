import Spanning.FiniteFill

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R b : ℕ} {a : Live (Vertex n)}

def power (L b : ℕ) := enc L (2^(enc L b).val)

theorem power_eq (h : Limits n L R) (le : b ≤ L) :
    (power L b).val = 2^b ∧ (plus (power L b) (power L b)).val = 2^(b+1) := by
  have v := exact_enc (x := b) (smaller (space h).total (by omega))
  have p := (batches_cap h le).1
  have e : 2^b+2^b = 2^(b+1) := by rw [pow_succ]; omega
  have q : (power L b).val = 2^b := by
    rw [power,v,exact_enc (smaller p (Nat.pow_le_pow_right (by decide) (Nat.le_succ b)))]
  exact ⟨q, by rw [plus_eq (by rw [q,e]; exact p),q,e]⟩

def resetSlots (L : ℕ) (a : Live (Vertex n)) (d : Vertex n → ℕ) (o : Order n) (b : ℕ) :
    CPU.Task (Live (Vertex n)) :=
  let lo := power L b
  let r := insertSlots a o.base d lo (plus lo lo) o.listed
  ⟨{a with index := r.val},2+r.steps⟩

theorem resetSlots_eq (h : Limits n L R) (z : Tags L a) (I : Input n) (o : Order n) (le : b ≤ L) :
    resetSlots L a I.degree o b = rebuild L a I.degree o b := by
  obtain ⟨left,right⟩ := power_eq h le
  have len : o.listed.length ≤ n := by
    rw [← List.toFinset_card_of_nodup o.unique,o.all,Finset.card_univ,Fintype.card_fin]
  have p := insert_slots h z o.base I _ _ left right o.listed len
  have e : 2^b+2^b = 2^(b+1) := by rw [pow_succ]; omega
  apply task_ext <;> simp only [resetSlots,p,rebuild,seq_steps,seq_val,bitAt,CPU.add,e,ret_val,ret_steps]
  omega

theorem start_eq (h : Limits n L R) (I : Input n) (o : Order n) :
    resetSlots L (blank o.base) I.degree o 0 = rebuild L (blank o.base) I.degree o 0 :=
  resetSlots_eq h (fun _ => small L) I o (Nat.zero_le _)

end Spanning.Memory.Register
