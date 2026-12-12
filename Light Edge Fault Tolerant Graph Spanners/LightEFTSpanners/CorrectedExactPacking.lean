import LightEFTSpanners.CorrectedPackingTest
import LightEFTSpanners.CorrectedExactSeed

/-! A finite reference packing producer. Each forest is sought among
sublists of the input rows. The search size is exponential in (q+1)m.
Only the proof of success uses the Eulerian existence theorem. -/
namespace LightEFTSpanners.Raw.Reference
open SimpleGraph LightSpanners Finset Hosts StoredForestHosts CorrectedVoting
variable {n q : ℕ}

def vectors {α : Type*} (xs : List α) : (p : ℕ) → List (Fin p → α) :=
  Nat.rec [Fin.elim0] (fun _ tail => xs.flatMap fun x => tail.map (Fin.cons x))

theorem vectors_mem {α : Type*} (xs : List α) (p : ℕ) (a : Fin p → α)
    (h : ∀ i, a i ∈ xs) : a ∈ vectors xs p := by
  induction p with
  | zero =>
    have he : a = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [he]
    exact List.mem_cons_self ..
  | succ p ih =>
    exact List.mem_flatMap.mpr ⟨a 0,h 0,List.mem_map.mpr
      ⟨Fin.tail a,ih _ (fun i => h i.succ),Fin.cons_self_tail a⟩⟩

theorem vectors_length {α : Type*} (xs : List α) (p : ℕ) :
    (vectors xs p).length = xs.length^p := by
  induction p with
  | zero => simp [vectors]
  | succ p ih =>
    change (xs.flatMap (fun x => (vectors xs p).map (Fin.cons (α:=fun _ : Fin (p+1) => α) x))).length = _
    rw [List.length_flatMap]
    simp [ih,pow_succ,mul_comm]

def pairs (xs : List (Row n)) : Edges n := xs.map (fun r => (r.u,r.v))

def packOptions (xs : List (Row n)) (q : ℕ) := vectors (pairs xs).sublists (q+1)

def pack (xs : List (Row n)) (Z : Finset (Key n)) (q : ℕ) : Forests n (q+1) :=
  ((packOptions xs q).find? (packingTest xs Z)).getD (fun _ => [])

theorem packOptions_length (xs : List (Row n)) (q : ℕ) :
    (packOptions xs q).length = 2^(xs.length*(q+1)) := by
  simp only [packOptions,vectors_length,List.length_sublists,pairs,List.length_map,pow_mul]

attribute [local instance] Classical.propDecidable

theorem represented {xs : List (Row n)} (hv : Valid xs)
    {F : SimpleGraph (Fin n)} (hF : F ≤ graph xs) :
    ∃ es ∈ (pairs xs).sublists, ExecutableVoting.graph (StoredSample.edgeSet es) = F := by
  refine ⟨pairs (restrictRows xs F.edgeFinset),
    List.mem_sublists.mpr (List.Sublist.map _ List.filter_sublist),?_⟩
  have he : edgeGraph F.edgeFinset = F := by
    ext a b
    exact ⟨fun h => mem_edgeFinset.mp h.1,fun h => ⟨mem_edgeFinset.mpr h,h.ne⟩⟩
  have h := restrict_graph hv (he.le.trans hF)
  rw [he] at h
  simp only [ExecutableVoting.graph,StoredSample.edgeSet,pairs,List.map_map]
  exact h

theorem pack_spec {xs : List (Row n)} (hv : Valid xs) {Z : Finset (Key n)}
    (hq : IsFTConnectivityPreserver (graph xs) (edgeGraph Z) q) :
    Packing (graph xs) (edgeGraph Z) (family (pack xs Z q)) := by
  obtain ⟨F,hF⟩ := packing_exists hq
  choose es hmem he using fun i => represented hv ((hF.forest i).1.trans hq.1)
  have hopt : es ∈ packOptions xs q := vectors_mem _ _ _ hmem
  have ht : packingTest xs Z es = true := by
    rw [packingTest_iff,show family es = F from funext he]
    exact hF
  rw [← packingTest_iff,pack]
  cases hn : (packOptions xs q).find? (packingTest xs Z) with
  | none => exact False.elim ((List.find?_eq_none.mp hn) _ hopt ht)
  | some ys => exact List.find?_some hn

end LightEFTSpanners.Raw.Reference
