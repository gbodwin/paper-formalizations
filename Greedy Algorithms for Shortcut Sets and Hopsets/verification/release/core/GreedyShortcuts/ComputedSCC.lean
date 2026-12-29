import GreedyShortcuts.FiniteReachabilityDP
import GreedyShortcuts.SCCLift

/-! Compute strongly connected components, their representatives, and their
original-edge condensation from a Boolean adjacency table. -/
namespace GreedyShortcuts.ComputedSCC

open Finset DirectedPaths SCCLift CanonicalSegments

variable {n : ℕ}

private def Linked (R : Vector (Vector Bool n) n) (u v : Fin n) : Bool :=
  R[v][u] && R[u][v]

private theorem linked_iff (edge : Fin n → Fin n → Bool) (u v : Fin n) :
    Linked (FiniteReachabilityDP.table edge) u v = true ↔
      Reachable (fun a b => edge a b = true) u v ∧ Reachable (fun a b => edge a b = true) v u := by
  simp only [Linked, Bool.and_eq_true, FiniteReachabilityDP.table_reaches,
    FiniteReachabilityDP.reaches_iff_reachable _ edge (fun _ _ => Iff.rfl)]

private def firstLinked (R : Vector (Vector Bool n) n) (v : Fin n) : Option (Fin n) :=
  (List.finRange n).find? (Linked R v)

private theorem firstLinked_exists (edge : Fin n → Fin n → Bool) (v : Fin n) :
    ∃ a, firstLinked (FiniteReachabilityDP.table edge) v = some a := by
  cases he : firstLinked (FiniteReachabilityDP.table edge) v with
  | none =>
    have hf := (List.find?_eq_none.mp he) v (List.mem_finRange v)
    exact False.elim (hf ((linked_iff edge v v).mpr ⟨reachable_refl _ _,reachable_refl _ _⟩))
  | some a => exact ⟨a,rfl⟩

private def leader (R : Vector (Vector Bool n) n) (v : Fin n) : Fin n :=
  (firstLinked R v).getD v

private theorem leader_mutual (edge : Fin n → Fin n → Bool) (v : Fin n) :
    let G := fun a b => edge a b = true
    let a := leader (FiniteReachabilityDP.table edge) v
    Reachable G v a ∧ Reachable G a v := by
  obtain ⟨a,ha⟩ := firstLinked_exists edge v
  have hc := (linked_iff edge v a).mp (List.find?_some ha)
  simpa only [leader, ha, Option.getD_some] using hc

private theorem leader_eq_of_mutual (edge : Fin n → Fin n → Bool) {u v : Fin n}
    (huv : Reachable (fun a b => edge a b = true) u v)
    (hvu : Reachable (fun a b => edge a b = true) v u) :
    leader (FiniteReachabilityDP.table edge) u = leader (FiniteReachabilityDP.table edge) v := by
  have hsame : firstLinked (FiniteReachabilityDP.table edge) u =
      firstLinked (FiniteReachabilityDP.table edge) v := by
    apply List.find?_congr
    intro w _
    apply Bool.eq_iff_iff.mpr
    rw [linked_iff, linked_iff]
    exact ⟨fun h => ⟨reachable_trans hvu h.1,reachable_trans h.2 huv⟩,
      fun h => ⟨reachable_trans huv h.1,reachable_trans h.2 hvu⟩⟩
  obtain ⟨a,ha⟩ := firstLinked_exists edge u
  simp only [leader, ← hsame, ha, Option.getD_some]

/-- All vertices in one component choose the same first indexed vertex. -/
private def leaders (edge : Fin n → Fin n → Bool) : Vector (Fin n) n :=
  let R := FiniteReachabilityDP.table edge
  Vector.ofFn (leader R)

private theorem leaders_fixed (edge : Fin n → Fin n → Bool) (v : Fin n) :
    (leaders edge)[(leaders edge)[v]] = (leaders edge)[v] := by
  have h := leader_mutual edge v
  simpa [leaders] using (leader_eq_of_mutual edge h.1 h.2).symm

private def representatives (L : Vector (Fin n) n) : List (Fin n) :=
  (List.finRange n).filter (fun v => L[v] == v)

private def indexing (edge : Fin n → Fin n → Bool) :
    Σ q : ℕ, Condensation (fun u v => edge u v = true) (Fin q) := by
  let L := leaders edge
  let R := representatives L
  have hmem (v : Fin n) : L[v] ∈ R :=
    List.mem_filter.mpr ⟨List.mem_finRange _,beq_iff_eq.mpr (leaders_fixed edge v)⟩
  let index (v : Fin n) : Fin R.length := ⟨R.idxOf L[v],List.idxOf_lt_length_iff.mpr (hmem v)⟩
  let rep (i : Fin R.length) : Fin n := R.get i
  have hrep (v : Fin n) : rep (index v) = L[v] :=
    List.getElem_idxOf (index v).isLt
  refine ⟨R.length,⟨index,rep,?_,?_,?_⟩⟩
  · intro i
    have hnodup : R.Nodup := (List.nodup_finRange n).filter _
    apply hnodup.injective_get
    change rep (index (rep i)) = rep i
    rw [hrep]
    exact beq_iff_eq.mp (List.mem_filter.mp (List.get_mem R i)).2
  · intro v
    rw [hrep]
    have hc := leader_mutual edge v
    simpa [L, leaders] using hc.symm
  · intro u v huv hvu
    apply Fin.ext
    change R.idxOf L[u] = R.idxOf L[v]
    exact congrArg R.idxOf (by
      simpa [L, leaders] using leader_eq_of_mutual edge huv hvu)

/-- A compact finite indexing and its materialized condensation edges. -/
structure Data (edge : Fin n → Fin n → Bool) where
  count : ℕ
  model : Condensation (fun u v => edge u v = true) (Fin count)
  edges : Finset (Fin count × Fin count)
  edges_spec : ∀ a b, (a,b) ∈ edges ↔ model.graph a b

def build (edge : Fin n → Fin n → Bool) : Data edge := by
  let D := indexing edge
  let J := (univ.filter fun e : Fin n × Fin n => edge e.1 e.2 = true).image
    (fun e => (D.2.project e.1,D.2.project e.2))
  refine ⟨D.1,D.2,J,?_⟩
  intro a b
  constructor
  · intro he
    obtain ⟨⟨u,v⟩,h,hm⟩ := mem_image.mp he
    exact ⟨u,v,(mem_filter.mp h).2,congrArg Prod.fst hm,congrArg Prod.snd hm⟩
  · rintro ⟨u,v,huv,rfl,rfl⟩
    exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,huv⟩,rfl⟩

variable {edge : Fin n → Fin n → Bool} (D : Data edge)

def Data.adjacency (a b : Fin D.count) : Bool := decide ((a,b) ∈ D.edges)

theorem Data.graph_eq : (fun a b => D.adjacency a b = true) = D.model.graph := by
  funext a b
  exact propext (by simp [Data.adjacency, D.edges_spec])

theorem Data.acyclic : Acyclic (fun a b => D.adjacency a b = true) :=
  D.graph_eq ▸ D.model.acyclic

theorem Data.count_le : D.count ≤ n := by
  simpa only [Fintype.card_fin] using D.model.component_card

end GreedyShortcuts.ComputedSCC
