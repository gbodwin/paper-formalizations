import Better.PricesMiddle

namespace Better.Balls
universe u

/-- Even when global size and density obey the balanced rounding window,
the local volume fits, and the two endpoint regimes are excluded. -/
def Admissible (K L : ℕ) : Prop :=
  ∀ n E b : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (P : Finset (V × V)),
    Fintype.card V ≤ n →
    BalancedInput L n E b (Fintype.card V) P.card →
    (∀ q ∈ P, G.Reachable q.1 q.2) →
    ∃ H ≤ G, (∀ q ∈ P, H.edist q.1 q.2 = G.edist q.1 q.2) ∧
      H.edgeSet.ncard ≤ K*E*Fintype.card V

theorem embed_parameters {L m p E b : ℕ} (hl : 0 < L)
    (e : 256*L < E) (w : 256*L*E < b^2)
    (cost : p^2 ≤ m*E^3) (cap : p ≤ (b*E)^2)
    (lin : p*b^3 ≤ 8*m*(b*E)) (rich : (b*E)^2 ≤ 4*p)
    (low : b^4*E ≤ 16*m) (high : m ≤ 8*b^4*E) :
    ∃ n, m ≤ n ∧ BalancedInput L n E b m p := by
  let n := b^7*E^3/8
  have he : 0 < E := by omega
  have wide : 256 ≤ b^2 :=
    (show 256 ≤ 256*L*E from (show 256 ≤ 256*L by omega).trans
      (Nat.le_mul_of_pos_right _ he)).trans w.le
  have wp : 0 < b := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at wide
  have w3 : 64 ≤ b^3 := (show 64 ≤ b^2 by omega).trans
    (Nat.pow_le_pow_right wp (by decide))
  have base : 8*b^4*E^3 ≤ n := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
    calc
      _ = 64*(b^4*E^3) := by ring
      _ ≤ b^3*(b^4*E^3) := Nat.mul_le_mul_right _ w3
      _ = _ := by ring
  have enough : E^3 ≤ n := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 8*b^4)).trans base
  have fit : m ≤ n := high.trans ((Nat.mul_le_mul_left _
    (Nat.le_self_pow (by decide : 3 ≠ 0) E)).trans base)
  have pos : 0 < n := lt_of_lt_of_le (by positivity : 0 < E^3) enough
  have a : 8*n ≤ b^7*E^3 := Nat.mul_div_le _ _
  have u : b^7*E^3 ≤ 16*n := by unfold n at *; omega
  have width : L*E < b^2 := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) w
  refine ⟨n,fit,enough,a,by omega,by omega,width,?_,cost,cap,lin,rich,low,high⟩
  apply Nat.lt_of_mul_lt_mul_left (a := 256)
  calc
    _ = (256*L)*E^7*E^6 := by ring
    _ ≤ (256*L)^7*E^7*E^6 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))
    _ = (256*L*E)^7*E^6 := by ring
    _ < (b^2)^7*E^6 := Nat.mul_lt_mul_of_pos_right
        ((Nat.pow_lt_pow_iff_left (by decide : 7 ≠ 0)).mpr w) (by positivity)
    _ = (b^7*E^3)^2 := by ring
    _ ≤ (16*n)^2 := Nat.pow_le_pow_left u 2
    _ = _ := by ring

theorem admissible_iff (L : ℕ) (hl : 0 < L) :
    (∃ K, Admissible.{u} K L) ↔ PreserverConjecture.{u} := by
  constructor
  · rintro ⟨K,h⟩
    apply (middle_iff (256*L) (by positivity)).mp
    refine ⟨K,?_⟩
    intro b E e w V inst G P reach cost cap lin rich low high
    obtain ⟨n,fit,ad⟩ := embed_parameters hl e w cost cap lin rich low high
    exact h n E b G P fit ad reach
  intro h
  obtain ⟨K,charge⟩ := (middle_iff L hl).mpr h
  refine ⟨K,?_⟩
  rintro n E b V inst G P _ ⟨_,_,_,e,w,_,cost,cap,lin,rich,low,high⟩ reach
  exact charge b E e w G P reach cost cap lin rich low high

theorem spanner_from_admissible {L K : ℕ} (hl : 0 < L) (buy : Admissible.{u} K L)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ RealGuarantee.{u} ε C (fun _ _ => True) :=
  conditional_real ((admissible_iff L hl).mp ⟨_,buy⟩) pos
end Better.Balls
