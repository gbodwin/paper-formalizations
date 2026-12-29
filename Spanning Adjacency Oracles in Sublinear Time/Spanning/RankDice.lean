import Spanning.ShuffleLaw
import Spanning.Fixed
import Spanning.Kernel

namespace Spanning.Shuffle
open Random Finset
variable {A : Type}

def expectation {X : Type} (E : Finset X) (g : X → ℚ) := (∑ x ∈ E, g x)/(E.card:ℚ)

theorem head_law (d : ℕ) (g : List ℕ → ℚ) :
    expectation (rolls (d+1) (d+1)) g =
      mean (d+1) (fun i => expectation (rolls d d) (fun t => g (i::t))) := by
  have inj : Function.Injective (fun p : ℕ × List ℕ => p.1 :: p.2) := by
    rintro ⟨x,xs⟩ ⟨y,ys⟩ h
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
  rw [expectation,rolls,card_image_of_injective _ inj,sum_image inj.injOn,card_product,card_range,
    Nat.succ_sub_one,Finset.sum_product,Nat.cast_mul,mean]
  simp only [expectation,Sampling.sum_rat_div,div_div,mul_comm]

theorem rolls_live (d : ℕ) : (rolls d d).Nonempty := by
  rw [← card_pos,rolls_card]
  exact Nat.factorial_pos _

theorem constant {X : Type} {E : Finset X} (h : E.Nonempty) (c : ℚ) :
    expectation E (fun _ => c) = c := by
  have p : (0:ℚ) < E.card := by exact_mod_cast card_pos.mpr h
  rw [expectation,sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ p.ne']

def dice : ℕ → ℕ → (List ℕ → Code A) → Code A
| 0,_,f => f []
| _+1,0,f => f []
| d+1,k+1,f => .ask (d+1) (Nat.succ_pos _) fun i => dice d k (fun t => f (i::t))

theorem dice_ideal (loss : Option A → ℚ) (d k : ℕ) (f : List ℕ → Code A) :
    Program.ideal loss (dice d k f) =
      expectation (rolls d d) (fun t => Program.ideal loss (f (t.take k))) := by
  induction d generalizing k f with
  | zero => simp [dice,rolls,expectation]
  | succ d ih =>
    cases k with
    | zero => simp only [dice,List.take_zero,constant (rolls_live _)]
    | succ k =>
      rw [dice,Program.ideal,head_law]
      simp only [List.take_succ_cons,ih]

end Spanning.Shuffle
