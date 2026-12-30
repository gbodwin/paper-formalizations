import DPUniform
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}

theorem Path.cross (a : Path G x y l) (s : List V) (i : x∈s) (j : y∉s)
    (e : V × V) (one : ∀ t∈G, t.1∈s → t.2∉s → t=e) : e∈l := by
  induction a with
  | nil => exact False.elim (j i)
  | @step x y z l h _ ih =>
    by_cases q : y∈s
    · exact List.mem_cons_of_mem _ (ih q j)
    exact List.mem_cons.mpr (.inl (one _ h i q).symm)

namespace Negative
def ints : Scale Int where
  zero := 0
  add := (·+·)
  le := (·≤·)
  refl := Int.le_refl
  trans := Int.le_trans
  total := Int.le_total
  left := Int.zero_add
  assoc := Int.add_assoc
  preAdd a _ _ := Int.add_le_add_iff_left a
  postAdd a _ _ := Int.add_le_add_iff_right a

def net : Arcs := [(0,2),(2,3),(3,4),(4,3),(3,2),(2,1)]
def demand : Arcs := [(0,1)]
def price (e : Nat × Nat) : Int := if e=(3,4) then -1 else 0

theorem through {l : Arcs} (w : cost ints price l < 0) : (3,4)∈l := by
  induction l with
  | nil => exact False.elim (Int.lt_irrefl _ w)
  | cons e t ih =>
    by_cases eq : e=(3,4)
    · exact List.mem_cons.mpr (.inl eq.symm)
    change price e + cost ints price t < 0 at w
    rw [price, ite_eq_right eq, Int.zero_add] at w
    exact List.mem_cons_of_mem _ (ih w)

theorem must {l : Arcs} (a : Path net 0 1 l) (w : cost ints price l < 0) :
    net ⊆ l := by
  obtain ⟨u,v,rfl,i,j⟩ := a.fromEdge (through w)
  have b := i.cross [0] (by decide) (by decide) (0,2) (by decide)
  have c := i.cross [0,1,2] (by decide) (by decide) (2,3) (by decide)
  cases j with
  | step _ p =>
    have r := p.cross [4] (by decide) (by decide) (4,3) (by decide)
    have s := p.cross [4,3] (by decide) (by decide) (3,2) (by decide)
    have t := p.cross [4,3,2] (by decide) (by decide) (2,1) (by decide)
    simp [net,List.cons_subset,b,c,r,s,t]

theorem whole {H : Arcs} (a : H.Sublist net)
    (h : Preserves (prices ints price) net H demand) : H=net := by
  have p : Path net 0 1 net :=
    .step (by decide) (.step (by decide) (.step (by decide)
      (.step (by decide) (.step (by decide) (.step (by decide) (.nil 1))))))
  obtain ⟨l,b,r⟩ := h (0,1) (by decide) net p
  have q : cost ints price l ≤ -1 := r
  have i := must (b.change (fun _ j => a.subset (b.subset j))) (by omega)
  have d : net.Nodup := by decide
  exact a.eq_of_length_le (d.length_le_of_subset (List.Subset.trans i b.subset))
end Negative

end Bridge.Clean.Distance
