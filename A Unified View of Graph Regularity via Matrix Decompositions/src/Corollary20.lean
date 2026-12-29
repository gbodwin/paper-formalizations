import Adaptive20
import Plant20
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Calibrated
open Oracle Learn GraphRegularity.Dynamic
variable {V : Type} [Fintype V] [Nonempty V]

theorem stops (A : Mat V) (find : Mat V → Cut V) {K ε C : ℝ} {a q s : ℕ}
    (ha : ∀ p, 0 ≤ A p) (hm : 0 < m A) (he : 0 < ε)
    (hk : 0 ≤ K) (hs : paper A s C)
    (pa : 0 < a) (factor : 2*C*(4*K+1) ≤ a) (den : 1/ε ≤ q)
    (enough : budget a q ≤ s) :
    stop A (slack K ε (m A)) find ≤ factorBudget K (a^2) * q^3 := by
  obtain ⟨d,hp⟩ := (prefix_iff A s C).mp hs
  have p := pseudo_mono A hp enough
  have hb : 0 ≤ C * m A := (mul_nonneg (mass_nn hp.1) (norm_nonneg _)).trans hp.2
  have pq : 0 < q := by exact_mod_cast (show (0:ℝ) < q from lt_of_lt_of_le (by positivity) den)
  have ht : total A = 2 * m A := by unfold m; ring
  have hs' : 0 < budget a q := by unfold budget; positivity
  have e := slope factor he den hm.le
  obtain ⟨hτ,hl,small,good,room⟩ := calibration hk he hm hb e
  rw [← ht] at small
  have tr := search A (slack K ε (m A)) find (Learn.length K ε (budget a q)) ha
    (by rw [ht]; positivity) hτ (by unfold Learn.length; omega) hs' p good hl small room
  exact (stop_le A _ find (r:=Learn.length K ε (budget a q))
    (by unfold Learn.length; omega) tr.2).trans
    (length_bound pq he hk den (by rw [budget,mul_pow]))

def capped (A : Mat V) (τ : ℝ) (find : Mat V → Cut V) (c q : ℕ) :=
  let r := stop A τ find
  if r ≤ Fintype.card V then
    let D := learned A τ find r
    let C := fun i : Fin r => chosen A D τ find i.val
    let F := fun t => candidates (resolution r (height (tree V))) t D C
    ∀ u v, (F u).card * (F v).card ≤
      2^(4*exponent c q) + (2*(Fintype.card V+1)^2)^4
  else (univ : Finset (Finset V)).card ≤ 2^(c*q^3)

theorem cap (A : Mat V) (τ : ℝ) (find : Mat V → Cut V) {c q : ℕ}
    (h : stop A τ find ≤ c*q^3) : capped A τ find c q := by
  let r := stop A τ find
  unfold capped
  dsimp only
  split
  next hh =>
    have hr : 0 < r := by rcases choice A τ find with z|z <;> unfold r <;> omega
    let D := learned A τ find r
    let C := fun i : Fin r => chosen A D τ find i.val
    let F := fun t => candidates (resolution r (height (tree V))) t D C
    let E := exponent c q
    let N := 2 * (Fintype.card V + 1)^2
    have b (t) : (F t).card ≤ 2^E * N := by
      apply (bounded_states hr D C t).trans
      apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (exponential h)))
      unfold E N
      exact le_of_eq (by ring)
    intro u v
    apply (Nat.mul_le_mul (b u) (b v)).trans
    change _ ≤ 2^(4*E) + N^4
    rw [mul_comm 4 E,pow_mul]
    have core (x y : ℕ) : x*y*(x*y) ≤ x^4+y^4 := by
      rcases le_total x y with t|t
      · have l := Nat.mul_le_mul_right y t
        exact (Nat.mul_le_mul l l).trans (le_trans (le_of_eq (show y*y*(y*y) = y^4 by ring)) (Nat.le_add_left _ _))
      · have l := Nat.mul_le_mul_left x t
        exact (Nat.mul_le_mul l l).trans (le_trans (le_of_eq (show x*x*(x*x) = x^4 by ring)) (Nat.le_add_right _ _))
    exact core _ _
  next hh =>
    rw [card_univ,Fintype.card_finset]
    exact Nat.pow_le_pow_right (by decide) ((le_of_not_ge hh).trans h)

def solves (A : Mat V) (ε : ℝ) (ok : ℕ → Prop) (b : Bool) (T : Finset V) :=
  ok T.card ∧ ∀ S : Finset V, ok S.card →
    signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) + ε*m A

def free (_ : ℕ) := True
def bis (V : Type) [Fintype V] (k : ℕ) := k = Fintype.card V / 2

theorem corollary_six (A : Mat V) (find : Mat V → Cut V) {K ε C : ℝ} {a q s : ℕ}
    (ha : ∀ p, 0 ≤ A p) (hm : 0 < m A) (he : 0 < ε)
    (hk : 0 ≤ K) (oracle : Guarantee find K) (hs : paper A s C)
    (pa : 0 < a) (factor : 2*C*(4*K+1) ≤ a) (den : 1/ε ≤ q)
    (enough : budget a q ≤ s) :
    let run := algorithm A K ε find
    let c := factorBudget K (a^2)
    let τ := slack K ε (m A)
    solves A ε free true (run free true) ∧
    solves A ε (bis V) true (run (bis V) true) ∧
    solves A ε (bis V) false (run (bis V) false) ∧
    stop A τ find ≤ c*q^3 ∧ capped A τ find c q := by
  intro run c τ
  have up := stops A find ha hm he hk hs pa factor den enough
  have w := works A find ha hm he hk oracle
  have sound (ok : ℕ → Prop) (b : Bool) (T : Finset V) (ht : ok T.card) :
      solves A ε ok b (run ok b) :=
    ⟨(w ok b T ht).1,fun S hS => (w ok b S hS).2⟩
  obtain ⟨S,_,sz⟩ := exists_subset_card_eq
    (show Fintype.card V / 2 ≤ (univ : Finset V).card by rw [card_univ]; omega)
  exact ⟨sound free true ∅ trivial,sound (bis V) true S sz,sound (bis V) false S sz,
    up,cap A τ find up⟩

end GraphRegularity.Calibrated
