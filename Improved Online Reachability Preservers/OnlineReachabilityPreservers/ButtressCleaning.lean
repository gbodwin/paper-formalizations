import OnlineReachabilityPreservers.ButtressTrial
import OnlineReachabilityPreservers.PeelOutput

/-! Both bridge conventions, output averages and unchanged cutoff.
The trial systems need only be simple and within the input mass bound. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Buttress
open Finset
variable {n p k r t : ℕ} {half : Bool} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
  {rows : Fin p → List (Fin n)} {trial : Ω → Fin p → List (Fin n)}

def Result (half : Bool) (k n p M R : ℕ) :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
    (∀ i, (out i).Nodup) ∧ localOrderAdmissible half k out ∧
    M ≤ R*mass out ∧ mass out ≤ M ∧ listOutputAverageCaps out

theorem indexed (nd : ∀ j, (rows j).Nodup) (ss : ∀ i j, (trial i j).Nodup)
    (cap : ∀ i, mass (trial i) ≤ mass rows)
    (pos : 0 < r) (pt : 0 < t) (few : ¬ Frequent half k r t rows trial)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows) :
    Result half k n p (mass rows) (392*(r*t)) := by
  obtain ⟨i,kept,sub,share,safe⟩ := safeTrial nd ss pos few
  let M := mass rows
  let K := mass kept
  have upper : K ≤ M := le_trans (sum_le_sum fun j _ => (sub j).length_le) (cap i)
  let H := min M (2*K)
  have low : M ≤ r*t*H := by
    unfold H
    rcases le_total M (2*K) with h|h
    · rw [min_eq_left h]
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos pos pt)
    rw [min_eq_right h]
    exact share.trans_eq (by change 2*(r*t)*K = r*t*(2*K); ring)
  by_cases small : H ≤ max n p
  · apply regularization_list_output_average_of_linear_mass_with_factor half hn hp dense long
    exact low.trans ((Nat.mul_le_mul_left _ small).trans (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨v,hv,q,hq,out,nd',ok,gain,top,caps⟩ :=
    regularization_list_output_average_of_rectangle_splits (M := H) kept
      (fun j => (sub j).nodup (ss i j)) half safe hn hp (by omega) (by omega)
      (min_le_right ..) (le_min upper (by change K ≤ 2*K; omega))
  exact ⟨v,hv,q,hq,out,nd',ok,low.trans ((Nat.mul_le_mul_left (r*t) gain).trans_eq (by ring)),
    top.trans (min_le_left ..),caps⟩

theorem failure (nd : ∀ j, (rows j).Nodup) (ss : ∀ i j, (trial i j).Nodup)
    (cap : ∀ i, mass (trial i) ≤ mass rows) (pos : 0 < r) (pt : 0 < t)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (bad : ¬ Result half k n p (mass rows) (392*(r*t))) :
    Frequent half k r t rows trial :=
  Classical.byContradiction fun few => bad (indexed nd ss cap pos pt few hn hp dense long)

theorem literal (distinct : Function.Injective rows) (valid : ∀ j, rows j ≠ [] ∧ (rows j).Nodup)
    (free : localOrderAdmissible half k rows) (two : 2 ≤ k)
    (ss : ∀ i j, (trial i j).Nodup) (cap : ∀ i, mass (trial i) ≤ mass rows)
    (pos : 0 < r) (pt : 0 < t) (few : ¬ Frequent half k r t rows trial)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ [] ∧ (out i).Nodup) ∧
      localOrderAdmissible half k out ∧
      mass rows ≤ 7056*(r*t)*mass out ∧ mass out ≤ mass rows ∧ listOutputAverageCaps out := by
  obtain ⟨v,hv,q,hq,out,inj,ne,nd,ok,gain,top,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (retention := 392*(r*t)) rows distinct (fun i => (valid i).1) (fun i => (valid i).2)
      free two hn hp dense (fun long => indexed (fun i => (valid i).2) ss cap pos pt few hn hp dense long)
  rw [← Nat.mul_assoc] at gain
  exact ⟨v,hv,q,hq,out,inj,fun i => ⟨ne i,nd i⟩,ok,gain,top,caps⟩

end OnlineReachabilityPreservers.Buttress
