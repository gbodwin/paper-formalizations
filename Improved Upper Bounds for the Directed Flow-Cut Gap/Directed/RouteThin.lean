import Directed.RoutePool
namespace Directed.Routes
open Finset Potential
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : ℚ} {f : V × V → ℚ} {R : ℚ} {x : V → ℚ}

open Poly Height
variable (G U a b B) (T : Finset (Key V))
def lhs (i : ↥T) := E G U a b i.val
def due (i : ↥T) := C G U a b B i.val

theorem primal (h : Paths G U a b B x) :
    LP.Primal (lhs G U a b T) (due G U a b B T) x := by
  refine ⟨h.1,fun i => ?_⟩
  unfold lhs E due C
  rcases pick_row G U a b B (Emit.index V) i.val with ⟨e,f⟩|⟨j,e,f⟩
  · simp [e,f]
  rw [e,f]; exact h.2 j

theorem tern (i : ↥T) (j : V) : UnitEntry (lhs G U a b T i j) := by
  unfold lhs E
  rcases pick_row G U a b 0 (Emit.index V) i.val with ⟨e,_⟩|⟨r,e,_⟩
  · simp [e,UnitEntry]
  rw [e]; exact entries _ _ _

theorem small {k : ℕ} (h : Small k (4*B)) (i : ↥T) : Small k (due G U a b B T i) := by
  unfold due C
  rcases pick_row G U a b B (Emit.index V) i.val with ⟨_,f⟩|⟨r,_,f⟩
  · rw [f]; exact zero _
  rw [f]; exact (matrix_bound _ h).rhs _

theorem optimum (h : Paths G U a b B x) :
    blocks G U a b B T x ↔
    ∃ y, Exact (lhs G U a b T) (due G U a b B T) Emit.objective x y := by
  have z : LP.Dual (lhs G U a b T) Emit.objective (fun _ => 0) := by simp [LP.Dual,Emit.objective]
  rw [exact_iff z]
  refine ⟨fun m => ⟨primal G U a b B T h,fun v r =>
    m v r.1 (fun i hi => r.2 ⟨i,hi⟩)⟩,?_⟩
  exact fun r v n p => r.2 v ⟨n,fun i => p _ i.property⟩

theorem thin (h : Paths G U a b B x) (z : blocks G U a b B T x)
    (irr : ∀ i ∈ T, ¬ blocks G U a b B (T.erase i) x) : T.card ≤ Fintype.card V := by
  obtain ⟨y,p,q,eq⟩ := (optimum G U a b B T h).mp z
  obtain ⟨v,u,r,t,e,_,_,sz⟩ := small_strong p q (tern G U a b T)
    (small G U a b B T (input _)) (fun _ => (one _).neg)
  have full : supp u = univ := by
    apply eq_univ_of_forall
    intro i
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun no => irr i.val i.property ?_⟩
    intro w n rows
    calc
      dot Emit.objective w ≤ ∑ j, (∑ k, lhs G U a b T k j * u k) * w j :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (t.2 j) (n j)
      _ = ∑ k, (∑ j, lhs G U a b T k j * w j) * u k := by
        simp only [sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ dot (due G U a b B T) u := by
        apply sum_le_sum
        intro k _
        by_cases d : k=i
        · simp [d,no]
        exact mul_le_mul_of_nonneg_right (rows _ (mem_erase.mpr
          ⟨fun m => d (Subtype.ext m),k.property⟩)) (t.1 k)
      _ ≤ dot Emit.objective x := e.symm.trans_le ((LP.weak r q).trans_eq eq.symm)
  simpa [full] using sz
end Directed.Routes
