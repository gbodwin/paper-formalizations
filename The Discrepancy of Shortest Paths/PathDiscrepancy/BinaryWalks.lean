import PathDiscrepancy.Sylvester
import PathDiscrepancy.Hops
import Mathlib.Data.List.Range

/-! Page 32. The two terminal vertices and the n pairs of internal vertices.
True denotes u and false denotes v. -/
namespace PathDiscrepancy.Hadamard
open Finset Ordered Drawing
variable {n : ℕ} {H : ℕ → ℕ → Bool}

abbrev V := ℕ × Bool
def src : V := (0,false)
def dst (n : ℕ) : V := (n+1,false)
def col (j : ℕ) (b : Bool) : V := (j+1,b)
def graphNodes (n : ℕ) : Finset V :=
  insert src (insert (dst n) ((range n ×ˢ (univ : Finset Bool)).image
    (fun x => col x.1 x.2)))

theorem graph_size (n : ℕ) : (graphNodes n).card = 2*n+2 := by
  have inj : Function.Injective (fun x : ℕ × Bool => col x.1 x.2) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    simpa [col] using h
  unfold graphNodes
  rw [card_insert_of_notMem,card_insert_of_notMem,card_image_of_injective _ inj,
    card_product,card_range,card_univ,Fintype.card_bool]
  · omega
  · simp [dst,col]
  · simp [src,dst,col]

theorem col_mem {j : ℕ} (hj : j < n) (b : Bool) : col j b ∈ graphNodes n :=
  mem_insert_of_mem (mem_insert_of_mem
    (mem_image.mpr ⟨(j,b),mem_product.mpr ⟨mem_range.mpr hj,mem_univ _⟩,rfl⟩))

def step (n : ℕ) (u v : V) :=
  u ∈ graphNodes n ∧ v ∈ graphNodes n ∧ (v.1 = u.1+1 ∨ u.1 = v.1+1)

def visit (n : ℕ) (H : ℕ → ℕ → Bool) (i j : ℕ) : V :=
  (j, if 0 < j ∧ j ≤ n then H i (j-1) else false)
def path (n : ℕ) (H : ℕ → ℕ → Bool) (i : ℕ) :=
  (List.range (n+2)).map (visit n H i)

theorem visits (H : ℕ → ℕ → Bool) (i j : ℕ) (hj : j < n+2) :
    visit n H i j ∈ graphNodes n := by
  by_cases h : 0 < j ∧ j ≤ n
  · rw [show visit n H i j = col (j-1) (H i (j-1)) by
      simp [visit,col,h,Nat.sub_add_cancel h.1]]
    exact col_mem (by omega) _
  rcases (show j = 0 ∨ j = n+1 by omega) with rfl|rfl
  · exact mem_insert_self _ _
  simp [visit,graphNodes,dst]

theorem equal_hops (n : ℕ) (H : ℕ → ℕ → Bool) (i : ℕ) :
    route (step n) src (dst n) (path n H i) ∧ (path n H i).Nodup ∧
    steps (path n H i) = n+1 ∧
    ∀ q, route (step n) src (dst n) q → n+1 ≤ steps q := by
  have inj : Function.Injective (visit n H i) := fun _ _ e => congrArg (@Prod.fst ℕ Bool) e
  refine ⟨⟨?_,?_,?_⟩,List.nodup_range.map inj,by simp [steps,path],?_⟩
  · simp [path,List.head?_range,src,visit]
  · simp [path,List.getLast?_range,dst,visit]
  · rw [path,List.isChain_map,List.isChain_range]
    intro j hj
    exact ⟨visits H i j (by omega),visits H i (j+1) (by omega),.inl rfl⟩
  intro q hq
  have a := (step_count (l := Prod.fst) (fun _ _ h => h.2.2) hq).1
  simpa [dst,src] using a

theorem on_column (H : ℕ → ℕ → Bool) (i j : ℕ) (hj : j < n) (b : Bool) :
    col j b ∈ (path n H i).toFinset ↔ H i j = b := by
  rw [List.mem_toFinset,path,List.mem_map]
  constructor
  · rintro ⟨t,_,eq⟩
    have e : t = j+1 := congrArg (@Prod.fst ℕ Bool) eq
    subst t
    simpa [visit,col,show j+1 ≤ n from hj] using eq
  intro eq
  exact ⟨j+1,List.mem_range.mpr (by omega),by simp [visit,col,show j+1 ≤ n from hj,eq]⟩

end PathDiscrepancy.Hadamard
