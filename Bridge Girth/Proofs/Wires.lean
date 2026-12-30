import ExactPrices
set_option autoImplicit false
namespace Bridge.Clean.Hop.Trade
variable {k m n r i j x y : Nat}

def jumps : List Nat → List (Nat × Nat)
  | [] => []
  | a::l => l.map (Prod.mk a) ++ jumps l

theorem jump {a : Nat} {l : List Nat} :
    (x,y) ∈ jumps (a::l) ↔ (x=a ∧ y ∈ l) ∨ (x,y) ∈ jumps l := by
  simp [jumps,eq_comm]; rw [and_comm]

theorem support {l : List Nat} (e : (x,y) ∈ jumps l) : x ∈ l ∧ y ∈ l := by
  induction l with
  | nil => simp [jumps] at e
  | cons a l ih =>
    rcases jump.mp e with ⟨rfl,h⟩|h
    · simp [h]
    exact ⟨List.mem_cons_of_mem _ (ih h).1,List.mem_cons_of_mem _ (ih h).2⟩

theorem simple {l : List Nat} (nd : l.Nodup) :
    System (fun (_ : Nat) x y => (x,y) ∈ jumps l) (fun _ x => x ∈ l) := by
  induction l with
  | nil => constructor <;> simp [jumps]
  | cons a l ih =>
    obtain ⟨no,nu⟩ := List.nodup_cons.mp nd
    have sys := ih nu
    refine ⟨?_,?_,fun h => support h,?_⟩
    · intro _ x h
      rcases jump.mp h with ⟨rfl,m⟩|e
      · exact no m
      exact sys.irr (p := 0) e
    · intro _ x y z h g
      rcases jump.mp g with ⟨rfl,m⟩|e
      · rcases jump.mp h with h|h
        · exact False.elim (no h.2)
        exact False.elim (no (support h).2)
      rcases jump.mp h with h|h
      · exact jump.mpr (.inl ⟨h.1,(support e).2⟩)
      exact jump.mpr (.inr (sys.trans (p := 0) h e))
    intro _ x y hx hy ne
    rcases List.mem_cons.mp hx with rfl|p <;> rcases List.mem_cons.mp hy with rfl|q
    · contradiction
    · exact .inl (jump.mpr (.inl ⟨rfl,q⟩))
    · exact .inr (jump.mpr (.inl ⟨rfl,p⟩))
    exact (sys.total (p := 0) p q ne).imp (fun h => jump.mpr (.inr h))
      (fun h => jump.mpr (.inr h))

def wire : Nat → List Nat
  | 0 => [2,8,14,20,0,6,12,18]
  | 1 => [5,11,17,23]
  | 2 => [4,10,16,22]
  | 3 => [3,9,15,21]
  | 4 => [1,7,13,19]
  | 5 => [5,6,14,19]
  | 6 => [4,11,13,18]
  | 7 => [3,10,12,23]
  | 8 => [2,9,17,22]
  | 9 => [1,8,16,21]
  | 10 => [0,7,15,20]
  | _ => []

def other : Nat → List Nat
  | 0 => [2,9,15,20,0,7,13,18]
  | 1 => [5,6,12,23]
  | 2 => [4,11,17,22]
  | 3 => [3,10,16,21]
  | 4 => [1,8,14,19]
  | 5 => [5,11,13,19]
  | 6 => [4,10,12,18]
  | 7 => [3,9,17,23]
  | 8 => [2,8,16,22]
  | 9 => [1,7,15,21]
  | 10 => [0,6,14,20]
  | _ => []

def labels := List.range 11
def nodes := List.range 24
def rows : Rows Nat Nat := labels.flatMap (fun r => (wire r).map (Prod.mk r))
def F (r x y : Nat) := r ∈ labels ∧ (x,y) ∈ jumps (wire r)

theorem incidence : inc rows r x ↔ r ∈ labels ∧ x ∈ wire r := by
  simp [inc,rows]

theorem valid : Data F rows labels nodes := by
  have info : ∀ r ∈ labels, (wire r).Nodup ∧ ∀ x ∈ wire r, x ∈ nodes := by decide
  refine ⟨⟨?_,?_,?_,?_⟩,by decide,List.nodup_range,List.nodup_range,?_,?_⟩
  · intro r x h
    exact (simple (info r h.1).1).irr (p := r) h.2
  · intro r x y z h g
    exact ⟨h.1,(simple (info r h.1).1).trans (p := r) h.2 g.2⟩
  · intro r x y h
    exact ⟨incidence.mpr ⟨h.1,(support h.2).1⟩,incidence.mpr ⟨h.1,(support h.2).2⟩⟩
  · intro r x y hx hy ne
    obtain ⟨m,a⟩ := incidence.mp hx
    exact ((simple (info r m).1).total (p := r) a (incidence.mp hy).2 ne).imp
      (fun z => ⟨m,z⟩) (fun z => ⟨m,z⟩)
  · rintro ⟨r,x⟩ h; exact (incidence.mp h).1
  rintro ⟨r,x⟩ h
  exact (info _ (incidence.mp h).1).2 _ (incidence.mp h).2

theorem size : rows.length = 48 := by decide

end Bridge.Clean.Hop.Trade
