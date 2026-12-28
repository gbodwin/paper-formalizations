import RestorableShortestPaths.PrivateSimulation

/-! # Public parameters for a polynomial workload

The compiler needs upper bounds on standalone dilation and congestion.
A common polynomial exponent bounds both and the job identifiers.
The prime search is deterministic and terminates by Bertrand's postulate.
-/

namespace RestorableShortestPaths.Schedule.Parameters

open Private (copiesPer layerCount)
def ell (n : Nat) := n.log2+1
def degree (n a c : Nat) := (c+a+12)*ell n
def buckets (n a c C : Nat) := 16*C/degree n a c+1
def floorPrime (u : Nat) := Nat.find (Seed.choose_prime (u+1) (by omega))
theorem prime_spec (u : Nat) : (floorPrime u).Prime ∧ u+1 < floorPrime u ∧ floorPrime u ≤ 2*(u+1) :=
  Nat.find_spec (Seed.choose_prime (u+1) (by omega))
def modulus (n m a c C : Nat) := floorPrime (max m (buckets n a c C*copiesPer n c))
instance (n m a c C : Nat) : Fact (modulus n m a c C).Prime := ⟨(prime_spec _).1⟩
def id (n a c C : Nat) {m : Nat} : Fin m → Fin (modulus n m a c C) :=
  Fin.castLE (by
    let u := max m (buckets n a c C*copiesPer n c)
    exact (Nat.le_max_left m _).trans ((Nat.le_succ u).trans (prime_spec u).2.1.le))
def rawWidth (n m a c C : Nat) := ell (modulus n m a c C*((layerCount n c*n)*degree n a c))
def radius (n d : Nat) := (2*d+1)*Padding.Execution.bits n
def setup (n a c d : Nat) := layerCount n c*(2*radius n d+degree n a c+d+2)
def slots (n a c d C : Nat) := setup n a c d+3*degree n a c*(d+buckets n a c C+1)

theorem horizon {n a c d C : Nat} (hn : 2 ≤ n) (hd : d ≤ n^a) (hc : C ≤ n^a) :
    n*n*(d+buckets n a c C+1)*n^(c+3) ≤ 2^degree n a c := by
  have hp : 1 ≤ n^a := Nat.one_le_pow _ _ (by omega)
  have hq : buckets n a c C ≤ 16*C+1 := Nat.succ_le_succ (Nat.div_le_self ..)
  have h₁ : d+buckets n a c C+1 ≤ 19*n^a := by omega
  have h₅ : 19 ≤ n^5 := by
    exact (by decide : 19 ≤ 2^5).trans (Nat.pow_le_pow_left hn _)
  have he : n ≤ 2^ell n := Nat.le_of_lt Nat.lt_log2_self
  calc
    _ ≤ n*n*(n^5*n^a)*n^(c+3) := by gcongr;exact h₁.trans (Nat.mul_le_mul_right _ h₅)
    _ = n^(c+a+10) := by ring
    _ ≤ n^(c+a+12) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (2^ell n)^(c+a+12) := Nat.pow_le_pow_left he _
    _ = _ := by rw [← pow_mul,Nat.mul_comm];rfl

theorem sufficient (n a c C : Nat) : 16*C ≤ degree n a c*buckets n a c C := by
  have hk : 0 < degree n a c := by unfold degree ell;positivity
  unfold buckets
  have hh := Nat.mod_lt (16*C) hk
  have he := Nat.mod_add_div (16*C) (degree n a c)
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem layer_setup_bound (n a c d : Nat) :
    setup n a c d ≤ 16*(c+2)*(c+a+25)*(d+1)*(ell n)^2 := by
  let t := ell n
  have ht : 1 ≤ t := Nat.le_add_left 1 _
  have hb : Padding.Execution.bits n = t+1 := by rfl
  have hl : layerCount n c = 16*((c+2)*t) := by rfl
  have hk : degree n a c = (c+a+12)*t := rfl
  unfold setup radius
  change layerCount n c * _ ≤ 16*(c+2)*(c+a+25)*(d+1)*t^2
  rw [hb,hl,hk]
  have hh : (2*((2*d+1)*(t+1))+(c+a+12)*t+d+2) ≤ (c+a+25)*(d+1)*t := by
    nlinarith only [show d ≤ d*t by simpa using Nat.mul_le_mul_left d ht,ht,
      Nat.zero_le ((c+a)*d*t), Nat.zero_le (d*t)]
  calc
    _ ≤ 16*((c+2)*t)*((c+a+25)*(d+1)*t) := Nat.mul_le_mul_left _ hh
    _ = _ := by ring

theorem execution_bound (n a c d C : Nat) :
    3*degree n a c*(d+buckets n a c C+1) ≤ 48*C+3*degree n a c*(d+2) := by
  have hdiv := Nat.mul_div_le (16*C) (degree n a c)
  unfold buckets
  nlinarith only [hdiv]

theorem slot_bound (n a c d C : Nat) :
    slots n a c d C ≤ 48*C + (16*(c+2)*(c+a+25)+3*(c+a+12))*(d+1)*(ell n)^2 + 3*degree n a c := by
  let t := ell n
  have ht : 1 ≤ t := Nat.le_add_left 1 _
  have hk : degree n a c = (c+a+12)*t := rfl
  have hsetup := layer_setup_bound n a c d
  have hmain := execution_bound n a c d C
  have hsq : t ≤ t^2 := by simpa [pow_two] using Nat.mul_le_mul_left t ht
  unfold slots
  calc
    _ ≤ 16*(c+2)*(c+a+25)*(d+1)*t^2 + (48*C+3*degree n a c*(d+2)) := Nat.add_le_add hsetup hmain
    _ ≤ _ := by dsimp only [t];rw [hk];dsimp only [t] at hsq; nlinarith only [Nat.mul_le_mul_left (3*(c+a+12)*(d+1)) hsq]

end RestorableShortestPaths.Schedule.Parameters

