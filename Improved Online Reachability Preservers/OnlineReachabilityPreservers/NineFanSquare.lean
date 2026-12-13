import OnlineReachabilityPreservers.NineFanGrid

/-! The grid produces t² distinct half bridges. Their fourth arc and last
vertex identify the marked incidence without any auxiliary data. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NineFan
open Finset Detour TerminalCut TerminalNine Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p h t : ℕ} {rows part : Family n p} {i R S : Fin p} {v x u y : Fin n}
  {a b : List (Fin p)}

def Marked (rows : Family n p) (i : Fin p) (v : Fin n) (B : Bridge (Before rows) 8) :=
  B.arc 8 < B.river ∧ B.arc 3 = i ∧ B.vertex 9 = v ∧
    Before rows i (B.vertex 3) v ∧ Before rows i v (B.vertex 4)

theorem Grid.square (g : Grid rows i v t) :
    ∃ f : Fin t × Fin t → Bridge (Before rows) 8,
      Function.Injective f ∧ ∀ j, Marked rows i v (f j) := by
  obtain ⟨P,F,_,away,across⟩ := g
  have choose (j : Fin t × Fin t) :
      ∃ B : Bridge (Before rows) 8, Marked rows i v B ∧ B.river = (F j.1).river ∧
        List.ofFn B.arc = (F j.1).front ++ i::(F j.2).six := by
    obtain ⟨_,_,B,river,last,early,arc,left,right,eq⟩ := across j.1 j.2
    exact ⟨B,⟨early,arc,last,left,right⟩,river,eq⟩
  choose f ok using choose
  refine ⟨f,?_,fun j => (ok j).1⟩
  rintro ⟨j,k⟩ ⟨l,m⟩ same
  have rivers : (F j).river = (F l).river :=
    (ok (j,k)).2.1.symm.trans ((congrArg Bridge.river same).trans (ok (l,m)).2.1)
  have eq : j = l := by
    by_contra ne
    exact away ne (front_mem List.mem_cons_self)
      (front_mem (List.mem_cons.mpr (.inl rivers)))
  subst l
  have labels := (ok (j,k)).2.2
  rw [same,(ok (j,m)).2.2] at labels
  have split : (F m).six = (F k).six :=
    (List.cons.inj (List.append_cancel_left labels)).2
  have e : m = k := by
    by_contra ne
    have size := (across j k).2.1
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil (l := (F k).six)
      (by intro no;rw [no,List.length_nil] at size;omega)
    exact away ne (six_mem (by rw [split];exact hu)) (six_mem hu)
  rw [e]

/-- A small set of bridge records can be used without defining a
decidable predicate or a global enumeration on all possible bridges. -/
theorem Grid.count (g : Grid rows i v t) (cover : Finset (Bridge (Before rows) 8))
    (hit : ∀ B, Marked rows i v B → B ∈ cover) : t^2 ≤ cover.card := by
  classical
  obtain ⟨f,inject,ok⟩ := g.square
  have le := card_le_card_of_injOn (s := (univ : Finset (Fin t × Fin t))) (t := cover)
    f (fun j _ => hit _ (ok j)) inject.injOn
  simpa [sq] using le

end OnlineReachabilityPreservers.NineFan
