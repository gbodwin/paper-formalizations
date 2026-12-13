import OnlineReachabilityPreservers.LastArcCleaning

/-! Test all large subfamilies of a single selection. Each surviving
triangle must have one step across blocks and both other steps within blocks. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {src rows : Fin p → List (Fin n)} {i j c a : Fin p} {x y z t : Fin n}

open Comparison RowBand
variable {original out : Family n p} {b r : ℕ}

def Thick (original src rows : Family n p) (b r : ℕ) :=
  ∀ (out : Family n p), (∀ i, (out i).Sublist (rows i)) → mass rows ≤ r*mass out →
    ∀ (K : Type) [Fintype K] [DecidableEq K] (key : Fin p × Fin n → K),
      r * mass (pool src out (mass original/p) b key) < mass out

theorem Stage.subcovered (stage : Stage original src rows)
    (ss : ∀ i, (original i).Nodup) (free : HalfBridgeFree (Before original) 6)
    (hp : 0 < p) (long : p ≤ mass original) (pb : 0 < b)
    (part : ∀ i, (out i).Sublist (rows i)) (large : mass rows ≤ r * mass out)
    {K : Type} [Fintype K] [DecidableEq K] (key : Fin p × Fin n → K)
    (many : mass out ≤ r * mass (pool src out (mass original/p) b key)) :
    Flat n p 6 (mass original) (price b (r*r)) := by
  have nd i := ((part i).trans ((stage.kept i).trans (stage.source i))).nodup (ss i)
  obtain ⟨last,sub,pay,safe⟩ := cut nd pb (mass original/p) src key
  have into i := (sub i).trans (part i)
  obtain ⟨base,ready⟩ := stage.lower ss free into
  refine LastArc.flat (fun i => (stage.source i).nodup (ss i)) base
    (fun i => (into i).trans (stage.kept i)) ready hp long
    (sum_le_sum fun i _ => (stage.source i).length_le) ?_ safe
  simp only [mul_assoc] at pay ⊢
  exact stage.active.trans (Nat.mul_le_mul_left _ (large.trans
    (Nat.mul_le_mul_left _ (many.trans (Nat.mul_le_mul_left _ pay)))))

theorem alternative (ss : ∀ i, (original i).Nodup) (free : HalfBridgeFree (Before original) 6)
    (hp : 0 < p) (long : p ≤ mass original) (pb : 0 < b) (r : ℕ) :
    Flat n p 6 (mass original) (max 128 (price b (r*r))) ∨
      ((∃ src rows, Stage original src rows) ∧
        ∀ src rows, Stage original src rows → Thick original src rows b r) := by
  classical
  rcases prepare ss free hp long with done|exist
  · exact .inl (done.weaken (le_max_left ..))
  by_cases flat : Flat n p 6 (mass original) (max 128 (price b (r*r)))
  · exact .inl flat
  refine .inr ⟨exist,?_⟩
  intro src rows stage out part large K inst dec key
  by_contra! many
  exact flat ((stage.subcovered ss free hp long pb part large key many).weaken (le_max_right ..))

/-- Compare the remaining equal-length problem
with the two output-average statements below. -/
def Test (b r C : ℕ) : Prop :=
  ∀ ⦃n p : ℕ⦄, 0 < n → 0 < p → ∀ original : Family n p,
    LiteralHalf 6 original → HalfMaximum n p 6 (mass original) → Hard original 6 b r →
    (∃ src rows, Stage original src rows) →
    (∀ src rows, Stage original src rows → Thick original src rows b r) →
    Flat n p 6 (mass original) C

theorem test_iff (pb : 0 < b) (r : ℕ) :
    (∃ C, Restricted 6 b r C) ↔ ∃ C, LastArc.Test b r C := by
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C,?_⟩
    exact fun _ _ hn hp original lit top hard _ _ => h hn hp original lit top hard
  rintro ⟨C,h⟩
  refine ⟨max C (max 128 (price b (r*r))),?_⟩
  intro n p hn hp original lit top hard
  have long : p ≤ mass original := by have := hard.1.1; omega
  rcases LastArc.alternative (fun i => (lit.2.1 i).2) lit.2.2 hp long pb r with done|⟨some,all⟩
  · exact done.weaken (le_max_right ..)
  exact (h hn hp original lit top hard some all).weaken (le_max_left ..)

theorem literal_iff (pb : 0 < b) (r : ℕ) :
    (∃ C, Literal 6 C) ↔ ∃ C, LastArc.Test b r C :=
  (literal_iff_restricted (by decide) (by decide) pb r).trans (test_iff pb r)

theorem indexed_iff (pb : 0 < b) (r : ℕ) :
    (∃ C, Indexed 6 C) ↔ ∃ C, LastArc.Test b r C :=
  (indexed_iff_restricted (by decide) (by decide) pb r).trans (test_iff pb r)

end OnlineReachabilityPreservers.LastArc
