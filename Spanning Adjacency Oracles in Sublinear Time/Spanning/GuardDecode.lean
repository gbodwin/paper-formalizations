import Spanning.TestHits
import Spanning.GuardBoost

namespace Spanning.Lower.Guard
open Finset
variable {n b N p q k d a : ℕ}

/-- Read both orientations. The returned bit is defined on promised
edges, with no implicit search for the port of a queried pair. -/
def symmetric (Q : ReaderTree n q) : ReaderTree n (q+q) :=
  double Q (fun v w => Q w v)

theorem on_edge (I : Input n) (Q : ReaderTree n q) (reg : ∀ v, I.degree v = d)
    (v w : Vertex n) (e : key v w ∈ I.graph) :
    ((symmetric Q v w).run I).1 = true ↔
      key v w ∈ projected (port n d) I (answers (port n d) I Q) := by
  simp only [symmetric,double,Screen.chain_run,Screen.transform_run,Bool.or_eq_true]
  have step (x y : Vertex n) (m : key x y ∈ I.graph) (h : ((Q x y).run I).1 = true) :
      key x y ∈ projected (port n d) I (answers (port n d) I Q) := by
    obtain ⟨t,ht⟩ := ticket_exists I reg x y m
    refine mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [readSlot,Screen.chain_run]
      change ((Q (atPort I t).1 (atPort I t).2).run I).1 = true
      rwa [ht]
    change key (atPort I t).1 (atPort I t).2 = _
    rw [ht]
  constructor
  · rintro (h|h)
    · exact step v w e h
    rw [key_swap] at e ⊢
    exact step w v e h
  intro m
  obtain ⟨t,ht,g⟩ := mem_image.mp m
  have h := (mem_filter.mp ht).2
  rw [readSlot,Screen.chain_run] at h
  change ((Q (atPort I t).1 (atPort I t).2).run I).1 = true at h
  change key (atPort I t).1 (atPort I t).2 = key v w at g
  rcases Frame.key_cases g with l|l
  · left
    rwa [l.1,l.2] at h
  · right
    rwa [l.1,l.2] at h

def success (a d : ℕ) (I : Input n) (Q : ReaderTree n q) :=
  ∃ H, Spans I.graph H ∧ a*H.card ≤ 2*(n*d) ∧
    ∀ v w, key v w ∈ I.graph → (((Q v w).run I).1 = true ↔ key v w ∈ H)

theorem as_lca (a : ℕ) (I : Input n) (reg : ∀ v, I.degree v = d)
    (rs : List (ReaderTree n q)) :
    mistakes (success a d) I (rs.map symmetric) ≤ mistakes (lcaGood d a) I rs := by
  induction rs with
  | nil => exact le_rfl
  | cons Q rs ih =>
    have e : lcaGood d a I Q → success a d I (symmetric Q) :=
      fun h => ⟨_,h.1,h.2,on_edge I Q reg⟩
    simp only [mistakes,List.map_cons,List.sum_cons] at *
    apply Nat.add_le_add _ ih
    unfold errorBit
    by_cases h : lcaGood d a I Q
    · simp [h,e h]
    simp [h]
    split <;> omega

/-- Worst-case direct sum for the regular family. The single decoder
library works for all graphs and all row orders in U. -/
theorem direct_sum (L : Fin b × Vertex n ≃ Vertex N)
    (U : Finset (Input n)) (live : U.Nonempty)
    (regular : ∀ I ∈ U, ∀ v, I.degree v = d)
    (bp : 0 < b) (np : 0 < n) (dp : 0 < d) (ap : 0 < a)
    (P : Scheme N p q)
    (ok : ∀ x ∈ Exposure.boards U b, 2*P.coins.card ≤ 3*(wins P (copies L x) k false).card)
    (budget : 32*(p*(n*d)+a*5*(2*k+p*(n*d))) ≤ b*(n*d)) :
    ∃ rs : List (ReaderTree n (probes q a + probes q a)), 0 < rs.length ∧
      ∀ I ∈ U, 3*mistakes (success a d) I rs ≤ rs.length := by
  obtain ⟨rs,rp,h⟩ := uniform_reader L U live regular bp np dp ap P ok budget
  refine ⟨rs.map symmetric,by simpa using rp,fun I hi => ?_⟩
  rw [List.length_map]
  exact (Nat.mul_le_mul_left _ (as_lca a I (regular I hi) rs)).trans (h I hi)

end Spanning.Lower.Guard
