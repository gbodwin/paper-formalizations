import OnlineReachabilityPreservers.NarrowBudgetSplit
import OnlineReachabilityPreservers.OrderedCutoff

/-! With a preliminary short-cycle deletion the equal-length output
can also retain the exclusion needed by the terminal splitting step. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NarrowBudget
open Finset Detour OrderedExpansion
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k W : ℕ} {rows mid kept : Fin p → List (Fin n)}
  {i j a b c d : Fin p} {x y z t u v : Fin n}
open Comparison
variable {g : ℕ}

theorem even (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) k) (large : 2 ≤ g)
    (prune : g*(g+1)+1 ≤ k) (budget : h+4 ≤ k) (pos : 0 < h)
    (hn : 0 < n) (hp : 0 < p) (long : p ≤ mass rows) :
    Small n p (mass rows) (2*cost g h*72) ∨
      Uniform n p (h+4) g (mass rows) (rowLoss g h) := by
  obtain ⟨core,sub,share,safe⟩ := eliminate_half_cycles rows ss (by omega : 0 < g)
    (fun _ le => free (le.trans prune))
  have nd (i) := (sub i).nodup (ss i)
  have ok : HalfBridgeFree (Before core) k :=
    localOrderAdmissible_of_sublist (half := true) ss sub free
  obtain ⟨a,part,left,first⟩ := reserve_one core nd pos
  obtain ⟨b,inside,right,second⟩ := reserve_one a (fun i => (part i).nodup (nd i)) pos
  have within (i) := (inside i).trans (part i)
  have valid : HalfBridgeFree (Before b) k :=
    localOrderAdmissible_of_sublist (half := true) nd within ok
  have stay : NoCycle b g := by
    intro i x y u step path nu off size
    exact safe (listBefore_of_sublist (nd i) (within i) step) (path.lift nd within) nu off size
  have base : Support core b k :=
    ⟨fun i _ _ e => listBefore_of_sublist (nd i) (within i) e,
      TerminalCut.unique_of_noCycle stay (by omega) valid (by omega),
      ok⟩
  have keep : mass rows ≤ cost g h * mass b := by
    rw [cost,mul_assoc,mul_assoc]
    exact share.trans (Nat.mul_le_mul_left _ (left.trans (Nat.mul_le_mul_left _ right)))
  have cap : mass b ≤ mass rows :=
    sum_le_sum fun i _ => ((within i).trans (sub i)).length_le
  rcases NarrowBudget.select nd part inside first second base budget hn hp long cap keep with low|pick
  · exact .inl low
  obtain ⟨T,inc,partMass,quiet⟩ := pick
  have allowed : HalfBridgeFree (Before b) (h+4) := fun _ le => valid (le.trans budget)
  exact .inr (uniform (fun i => (within i).nodup (nd i)) allowed base.one stay hp long cap T
    inc partMass quiet)

end OnlineReachabilityPreservers.NarrowBudget
