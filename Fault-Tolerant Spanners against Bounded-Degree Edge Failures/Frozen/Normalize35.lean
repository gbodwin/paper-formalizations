prelude
import Deficit35
namespace Appendix
open JointCover Host Fabric Tickets Rounding
variable {A V E : Type} [DecidableEq A] [DecidableEq E]
  {ends : A → V × V} {phys : E → V × V} {xs : List A} {D : A → Nat}
  {G : List E} {L c M B : Nat} {p : A → List (List E)}

def seeds (xs : List A) (p : A → List (List E)) := law [] p xs

def useAt (e : E) (r : List E) := mass r (hit e)

def supplyAt (xs : List A) (p : A → List (List E)) (e : E) (a : A) :=
  mass (seeds xs p) (fun f => useAt e (f a))

def bill (xs : List A) (p : A → List (List E)) (D : A → Nat) (e : E) :=
  total (jobs xs D) (fun z f => useAt e (f z.1)) (seeds xs p)

theorem account (xs : List A) (p : A → List (List E)) (D : A → Nat) (e : E) :
    bill xs p D e = mass xs (fun a => D a * supplyAt xs p e a) :=
  splitSum xs D (supplyAt xs p e)

variable (h : Supply ends phys xs D G L c M B p)
include h

theorem perPair (e : E) {a : A} (ha : a ∈ xs) :
    D a * supplyAt xs p e a * B ≤
      (mass (p a) (useAt e) + loss p D B a) * (seeds xs p).length := by
  have hu : supplyAt xs p e a ≤ (seeds xs p).length := by
    calc
      _ ≤ mass (seeds xs p) (fun _ => 1) :=
        mono fun f hf => oneHit (h.once a ha _ (legal hf a ha)) e
      _ = _ := by rw [mconst,Nat.mul_one]
  have eq : supplyAt xs p e a * (p a).length =
      mass (p a) (useAt e) * (seeds xs p).length := marginal [] p ha (useAt e)
  have hs : (p a).length + loss p D B a = D a * B := Nat.add_sub_of_le (h.limit a ha)
  rw [Nat.mul_comm (D a),Nat.mul_assoc,← hs,Nat.mul_add,eq,Nat.add_mul]
  rw [Nat.mul_comm (supplyAt xs p e a)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _

/-- The missing mass is only charged once across all pairs. -/
theorem expected {e : E} (he : e ∈ G) :
    100 * bill xs p D e ≤ (100*c+1) * (seeds xs p).length := by
  have hu : bill xs p D e * B ≤
      (c * B + mass xs (loss p D B)) * (seeds xs p).length := by
    rw [account,← mscale]
    apply Nat.le_trans (mono (fun _ ha => perPair h e ha))
    rw [mscale,mplus]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add (h.capacity e he) (Nat.le_refl _))
  apply Nat.le_of_mul_le_mul_right _ h.denom
  rw [Nat.mul_assoc 100]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hu)
  rw [← Nat.mul_assoc 100,Nat.mul_add]
  calc
    _ ≤ (100*(c*B)+B) * (seeds xs p).length :=
      Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.le_refl _) (missing h))
    _ = _ := by rw [Nat.add_mul (100*c) 1,Nat.one_mul]; simp only [Nat.add_mul]; ac_rfl

def choose (z : A × Nat) (f : A → List E) := f z.1

theorem standard (hc : 0 < c) :
    Fractional (fun z => ends z.1) phys (jobs xs D) G L c (seeds xs p) choose := by
  refine ⟨pos [] (live h),?_,?_,?_⟩
  · intro z hz i hi
    have ha := (tagged.mp hz).1
    exact h.short _ ha _ (legal hi _ ha)
  · intro z hz i hi
    have ha := (tagged.mp hz).1
    exact h.once _ ha _ (legal hi _ ha)
  · intro e he
    change 99 * bill xs p D e ≤ 100*c*(seeds xs p).length
    have hw := expected h he
    have hc' := Nat.le_mul_of_pos_left (seeds xs p).length hc
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hw
    rw [Nat.mul_assoc]
    omega

end Appendix
