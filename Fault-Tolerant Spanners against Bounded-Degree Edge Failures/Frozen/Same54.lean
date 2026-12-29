prelude
import Selector54
namespace Transfer54
open JointCover Prose51 Repair52 Branch38
variable {N t s D β f A ell b : Nat} {input : Graph N}

variable {C B P a d : Nat}

def claimed13 (input : Graph N) (f k B C P : Nat) (Y : Graph N) :=
  ∃ b, b^k ≤ N ∧ Rounding.result id input Y f (B*k^(C*k)) (N*f*b*P)

def claimed14 (input : Graph N) (f s A ell B C P : Nat) (Y : Graph N) :=
  ∃ c, c^s ≤ N^(132*C) ∧ Rounding.result id input Y f (B*ell)
    (N*f*c*overhead N A^C*P)

theorem preserve (hn : 0<N) (he : 0<ell) (hc : 0<C)
    (hi : ExactOrder.Hypothesis N s A ell) {Y : Graph N}
    (ok : claimed13 input f (select N ell C) B C P Y) :
    claimed14 input f s A ell B C P Y := by
  obtain ⟨b,hb,nd,⟨sub,walk⟩,len⟩ := ok
  obtain ⟨hk,_,extra,le⟩ := selector (N:=N) hc he
  have stop := stopping hn he (show mode 16 3 by exact .inl ⟨rfl,rfl⟩) hi
  obtain ⟨c,cp,k⟩ := price_for_order hn hk stop extra hb
  refine ⟨c,cp,nd,⟨sub,?_⟩,Nat.le_trans len ?_⟩
  · intro F nf hk i j w p
    obtain ⟨l,z,e,h⟩ := walk F nf hk i j w p
    exact ⟨l,z,Nat.le_trans e (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)),h⟩
  · rw [Nat.mul_assoc (N*f) c]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ k)

/-- The algorithm and its law are unchanged at the selected parameter.
The premise is its own unweighted performance guarantee, only at depths up to L N. -/
theorem same_algorithm (hn : 0<N) (he : 0<ell) (hc : 0<C)
    (hi : ExactOrder.Improvement N s A ell)
    (algorithm : Nat → List (Graph N))
    (bound : ∀ k, 1≤k → k≤L N → risk (algorithm k) (claimed13 input f k B C P) a d) :
    risk (algorithm (select N ell C)) (claimed14 input f s A ell B C P) a d := by
  obtain ⟨l,r,_,_⟩ := selector (N:=N) hc he
  have m := Duo47.map_risk (g:=id) (Q:=claimed14 input f s A ell B C P) (bound _ l r)
    (fun _ h => preserve hn he hc (ExactOrder.specialize hi) h)
  rw [List.map_id] at m
  exact m
end Transfer54
