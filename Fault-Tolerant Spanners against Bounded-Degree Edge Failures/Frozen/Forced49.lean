prelude
import Expand49
namespace Blocks49
open JointCover LocalGraph
variable {n m k a W : Nat}

theorem active (p : 2≤m) (h : m≤n) :
    ∃ e ∈ left n m, e.1 ∈ part n m ∧ e.2 ∈ part n m := by
  have z : 2≤(part n m).length := by rw [partLen h];exact p
  let x := (part n m)[0]'(by omega)
  let y := (part n m)[1]'(by omega)
  have u : x ∈ part n m := List.getElem_mem _
  have v : y ∈ part n m := List.getElem_mem _
  have ne : x ≠ y := fun e => Nat.zero_ne_one ((List.nodup_append.mp ndPart).1.getElem_inj.mp e)
  have d : Coordinate.Adj (left n m) x y := adj.mpr ⟨by simp [color,u,v],ne⟩
  rcases d with d|d
  · exact ⟨_,d,u,v⟩
  · exact ⟨_,d,v,u⟩

theorem forced {v : Fin k → Fin n} (inj : ∀ i j, v i=v j → i=j)
    (touch : ∃ i, v i ∈ part n m)
    (conn : ∀ i j, ∃ d, AtMost id (left n m) d (v i,v j)) (h : m≤n) : k≤m := by
  obtain ⟨i,hi⟩ := touch
  have sub : (vs k).map v ⊆ part n m := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,l,t,_,ok⟩ := conn i j
    have eq : color m (v i)=color m (v j) :=
      stable t (fun e he => .inr (.inl (ok e he)))
    simpa [color,hi] using eq.symm
  have e := (Grid.uniqMap (nd k) inj).length_le_of_subset sub
  rwa [List.length_map,size,partLen h] at e

def Impossible (n m W a : Nat) :=
  ∀ (J : Type) (js : List J) (s : J → Nat) (v : ∀ i, Fin (s i) → Fin n),
    (∀ e ∈ left n m, ∃ i ∈ js, ∃ u, v i u=e.1) →
    (∀ i ∈ js, ∀ u w, v i u=v i w → u=w) →
    (∀ i ∈ js, ∀ u w, ∃ d, AtMost id (left n m) d (v i u,v i w)) →
    ∃ i ∈ js, s i≤m ∧ (∃ z : Fin (s i), v i z ∈ part n m) ∧
      ∀ f : State (s i), ∀ u, load id (graph f) u*a < W

theorem obstruction (h : m≤n) (p : 2≤m) (small : m*a<W) :
    Impossible n m W a := by
  intro J js s v cv inj conn
  obtain ⟨e,he,t,_⟩ := active p h
  obtain ⟨i,hi,u,hu⟩ := cv _ he
  have hit : v i u ∈ part n m := hu.symm ▸ t
  have z := forced (inj i hi) ⟨u,hit⟩ (conn i hi) h
  refine ⟨i,hi,z,⟨u,hit⟩,fun f w => ?_⟩
  rw [valence]
  apply Nat.lt_of_le_of_lt _ small
  apply Nat.mul_le_mul_right
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [row_len];omega)
end Blocks49
