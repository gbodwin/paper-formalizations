import OriginGuard
set_option autoImplicit false
namespace Bridge.Clean.Origin
open Dye
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs xs : List V} {p n T k h D : Nat} {x y z : P × V}

variable {f : P × V → P × Nat}

/-- Disjoint charged endpoints. Each later certificate can use only
incidences still present after deleting the preceding endpoints. -/
inductive Pack (E : Edge P V) (f : P × V → P × Nat) (k : Nat) :
    Rows P V → Nat → Prop where
  | nil (s : Rows P V) : Pack E f k s 0
  | step {s : Rows P V} {q : P} {x y : V} {j l : Nat} {v : Nat → V}
      (back : E q y x) (a : inc s q x) (b : inc s q y)
      (diff : f (q,x)≠f (q,y))
      (price : l+3≤k) (start : v 0=x) (stop : v l=y)
      (chain : ∀ i, i<l → Across E f s (v i) (v (i+1)))
      (rest : Pack E f k (select s (fun z => z≠(q,x) ∧ z≠(q,y))) j) :
      Pack E f k s (j+1)

theorem packing {s : Rows P V} (nd : s.Nodup) (f : P × V → P × Nat) (k : Nat) :
    ∃ t j, List.Sublist t s ∧ s.length≤List.length t+2*j ∧ Guard E f t k ∧ Pack E f k s j := by
  by_cases good : Guard E f s k
  · exact ⟨s,0,List.Sublist.refl _,by omega,good,.nil s⟩
  apply Classical.byContradiction
  intro no
  apply good
  intro q x y back a b diff l v price start stop chain
  let pred := fun z => z≠(q,x) ∧ z≠(q,y)
  let u := select s pred
  have loss : count s (fun z => ¬pred z) ≤ 2 := by
    apply (sub.nodup nd).length_le_of_subset (l₂:=[(q,x),(q,y)])
    intro z m
    have := (sel.mp m).2
    simp only [List.mem_cons]
    unfold pred at this;grind
  have drop : 0<count s (fun z => ¬pred z) :=
    List.length_pos_of_mem ((sel (x:=(q,x))).mpr ⟨a,fun h => h.1 rfl⟩)
  have e : u.length+count s (fun z => ¬pred z)=s.length := part s pred
  have lt : u.length<s.length := by omega
  obtain ⟨t,j,tu,bill,g,p⟩ := packing (s:=u) (sub.nodup nd) f k
  exact no ⟨t,j+1,tu.trans sub,by omega,g,.step back a b diff price start stop chain p⟩
termination_by s.length

theorem dichotomy (d : Data E s ps vs) (pos : 0<s.length) (free : Free E A k)
    {o : Bool} (mode : Mode o A) :
    CleanWitness o vs.length ps.length k s.length ∨
      ∃ u j,List.Sublist u s ∧ s.length<8*j ∧ Pack E (bands E s ps.length) k u j := by
  by_cases bad : ∃ u j,List.Sublist u s ∧ s.length<8*j ∧ Pack E (bands E s ps.length) k u j
  · exact .inr bad
  left
  apply repair d pos free mode
  intro _ u _ _ us size _
  obtain ⟨t,j,tu,loss,g,p⟩ := packing (E:=E) (us.nodup d.nd) (bands E s ps.length) k
  have := Nat.le_of_not_gt (fun lt => bad ⟨u,j,us,lt,p⟩)
  exact ⟨t,tu,by omega,g⟩

end Bridge.Clean.Origin
