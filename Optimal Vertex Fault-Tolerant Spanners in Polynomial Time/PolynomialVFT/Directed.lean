import PolynomialVFT.Machine
namespace PolynomialVFT.Memory
open Propagation Relation Finset
variable {n : ℕ}

def path (E : List (Edge n)) := ReflTransGen (fun i j => (i,j) ∈ E)

theorem embedding (E : List (Edge n)) (i j : Fin n) :
    connected (E.map edge).toFinset (tag i) (tag j) ↔ path E i j := by
  constructor
  · have aux (x : Node (Fin n)) (h : connected (E.map edge).toFinset (tag i) x) :
        path E i x.1 := by
      induction h with
      | refl => exact .refl
      | @tail x y _ he ih =>
        obtain ⟨⟨u,v⟩,hu,hh⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
        rcases Prod.mk.inj hh with ⟨rfl,rfl⟩
        exact ih.tail hu
    exact aux (tag j)
  · intro h
    induction h with
    | refl => exact .refl
    | @tail x y _ he ih => exact ih.tail (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(x,y),he,rfl⟩))

def execute (E : List (Edge n)) := E.foldl write (initialStore n)

/-- Direct array implementation for every finite directed insertion history
on numbered vertices. The charge is in table and list operations. -/
theorem verified (E : List (Edge n)) :
    (execute E).charge ≤ 4*n^2 + 18*n*E.length ∧
    ∀ i j, query (execute E) i j = true ↔ path E i j := by
  have hn : (domain n).Nodup :=
    (List.nodup_finRange n).map (fun _ _ h => (Prod.mk.inj h).1)
  have hm (i : Fin n) : tag i ∈ domain n := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have he (a) (ha : a ∈ E.map edge) : a ∈ (domain n).toFinset ×ˢ (domain n).toFinset := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact mem_product.mpr ⟨List.mem_toFinset.mpr (hm _),List.mem_toFinset.mpr (hm _)⟩
  have h := theorem41 (domain n) hn (E.map edge) he
  have hv : view (execute E) = (E.map edge).foldl push (start (domain n)) := by
    rw [execute,simulate,initial_eq]
  dsimp only at h
  rw [← hv,List.length_map,show (domain n).length = n by simp [domain]] at h
  refine ⟨h.1,fun i j => ?_⟩
  simpa only [view,read_source,read_bit,query] using
    (h.2 _ (hm i) (tag j)).trans (embedding E i j)
end PolynomialVFT.Memory
