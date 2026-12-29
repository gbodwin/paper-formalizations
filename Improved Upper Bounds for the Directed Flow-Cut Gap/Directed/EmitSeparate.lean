import Directed.PolyLayout
namespace Directed.Emit
open Poly Maker Finset
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) (x : V → ℚ)

def separate : Option (Finset V) :=
  match Program.best G U x a b with
  | none => none
  | some t => if Program.len x t < 1 then some t.toFinset else none

theorem violated (hx : ∀ j, 0 ≤ x j) {S : Finset V}
    (h : separate G U a b x = some S) :
    S ⊆ U ∧ Can G S a b ∧ ∑ j ∈ S, x j < 1 := by
  unfold separate at h
  split at h
  · contradiction
  next t e =>
    split at h
    · next lt =>
        cases h
        obtain ⟨p,s⟩ := Program.dp_path e
        exact ⟨fun j hj => s j (List.mem_toFinset.mp hj),
          p.can fun j hj => List.mem_toFinset.mpr hj,(Program.distinct_le hx t).trans_lt lt⟩
    contradiction

theorem separated (hx : ∀ j, 0 ≤ x j) :
    separate G U a b x = none ↔ ∀ S ∈ rowSet G U a b, 1 ≤ ∑ j ∈ S, x j := by
  constructor
  · intro h S hs
    obtain ⟨s,p⟩ := (mem_filter.mp (mem_filter.mp hs).1).2
    obtain ⟨t,e,le⟩ := Program.best_min hx s p
    by_contra! lt
    simp [separate,e,le.trans_lt lt] at h
  intro h
  cases e : separate G U a b x with
  | none => rfl
  | some S =>
    obtain ⟨s,p,lt⟩ := violated G U a b x hx e
    have m : S ∈ active G U a b := mem_filter.mpr ⟨mem_univ _,s,p⟩
    obtain ⟨T,t,u⟩ := Rational.find_row _ m
    exact False.elim ((not_le.mpr lt) ((h _ t).trans
      (sum_le_sum_of_subset_of_nonneg u (fun j _ _ => hx j))))

def primal (B : ℚ) : Bool :=
  decide (∀ j, 0 ≤ x j ∧ x j ≤ 4*B) && (separate G U a b x).isNone

theorem primal_iff (B : ℚ) :
    primal G U a b x B = true ↔
      LP.Primal (matrix (rowSet G U a b)) (rhs (rowSet G U a b) B) x := by
  simp only [primal,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨q,h⟩
    have nn := fun j => (q j).1
    refine ⟨nn,?_⟩
    rintro (j|S)
    · simpa [matrix,rhs,ite_mul] using (q j).2
    simpa [matrix,rhs,ite_mul,sum_ite_mem] using (separated G U a b x nn).mp h S S.property
  rintro ⟨nn,c⟩
  refine ⟨fun j => ⟨nn j,?_⟩,(separated G U a b x nn).mpr ?_⟩
  · simpa [matrix,rhs,ite_mul] using c (.inl j)
  intro S h
  simpa [matrix,rhs,ite_mul,sum_ite_mem] using c (.inr ⟨S,h⟩)
end Directed.Emit
