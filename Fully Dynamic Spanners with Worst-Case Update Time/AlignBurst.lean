import AlignAppendix
namespace DynamicSpanners.Align.Burst
open Regroup.Link Restore Finset

abbrev Node (m : ℕ) := Fin (m+1) ×ₗ Bool
variable {m : ℕ}
def pt (i : Fin (m+1)) (b : Bool) : Node m := toLex (i,b)

@[simp] theorem dec (i j : Fin (m+1)) (b c : Bool) :
    pt i b = pt j c ↔ i=j ∧ b=c := by
  exact ⟨fun h => Prod.mk.inj (congrArg ofLex h), by rintro ⟨rfl,rfl⟩;rfl⟩

def S (m : ℕ) := univ.image fun i : Fin (m+1) => pt i true
def before (m : ℕ) : Graph (Node m) :=
  univ.biUnion fun i : Fin m => {(pt i.succ false,pt i.succ true),(pt i.succ false,pt 0 false)}
def edge (m : ℕ) : Node m × Node m := (pt 0 true,pt 0 false)
def after (m : ℕ) := insert (edge m) (before m)

theorem pre (x y : Node m) :
    (x,y) ∈ before m ↔ ∃ i : Fin m, x=pt i.succ false ∧ (y=pt i.succ true ∨ y=pt 0 false) := by
  simp [before, and_or_left]

theorem post (x y : Node m) :
    (x,y) ∈ after m ↔ (x=pt 0 true ∧ y=pt 0 false) ∨ (x,y) ∈ before m := by
  simp [after,edge]

theorem toggle (m : ℕ) : flip (before m) (edge m) = after m := by
  have h : edge m ∉ before m := by simp [edge,pre]
  exact ite_eq_right h

@[local simp] theorem notSucc (i : Fin m) : (0 : Fin (m+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm

theorem directed (m : ℕ) : Single (after m) := by
  intro x y a b
  rcases (post ..).mp a with ⟨rfl,rfl⟩|a
  · simp [post,pre] at b
  obtain ⟨i,rfl,h⟩ := (pre ..).mp a
  rcases h with rfl|rfl <;> simp [post,pre] at b

theorem degree (m : ℕ) : Degree (after m) 2 := by
  intro x
  let c := pt (ofLex x).1 true
  have sub : out (after m) x ⊆ {c,pt 0 false} := by
    intro y h
    rcases (post ..).mp (mem_filter.mp h).2 with ⟨_,rfl⟩|a
    · simp
    obtain ⟨i,rfl,f⟩ := (pre ..).mp a
    rcases f with rfl|rfl
    · exact mem_insert_self ..
    · simp
  exact (card_le_card sub).trans ((card_insert_le ..).trans (by simp))

theorem hub (m : ℕ) :
    color (before m) (S m) (pt 0 false) = none ∧
    color (after m) (S m) (pt 0 false) = some (pt 0 true) := by
  have old : nbr (before m) (pt 0 false) ∩ S m = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v h
    obtain ⟨a,b⟩ := mem_inter.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp b
    simp [mem_nbr,Adj,pre] at a
  have new : nbr (after m) (pt 0 false) ∩ S m = {pt 0 true} := by
    ext v
    constructor
    · intro h
      obtain ⟨a,b⟩ := mem_inter.mp h
      obtain ⟨j,_,rfl⟩ := mem_image.mp b
      simp [mem_nbr,Adj,post,pre] at a
      simp [a]
    · intro h
      obtain rfl := mem_singleton.mp h
      exact mem_inter.mpr ⟨mem_nbr.mpr (.inr (mem_insert_self ..)),mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
  exact ⟨(free ..).mpr old,(least ..).mpr (by simp [new])⟩

theorem tailColor (i : Fin m) :
    color (after m) (S m) (pt i.succ false) = some (pt i.succ true) := by
  apply (least ..).mpr
  constructor
  · exact mem_inter.mpr ⟨mem_nbr.mpr (.inl ((post ..).mpr (.inr
      ((pre ..).mpr ⟨i,rfl,.inl rfl⟩)))),mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩
  · intro x h
    obtain ⟨a,b⟩ := mem_inter.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp b
    simp [mem_nbr,Adj,post,pre] at a
    grind

def boxAt (G : Graph (Node m)) (i : Fin m) := byPair (full G (S m)) (some (pt 0 true))
  (some (pt i.succ true))

theorem empty_old (i : Fin m) : boxAt (before m) i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨u,v⟩ h
  obtain ⟨a,b⟩ := (pair ..).mp h
  change color (before m) (S m) v = some (pt 0 true) at a
  have c := (mem_nbr.mp (mem_inter.mp ((least ..).mp a).1).1)
  simp only [Adj,pre] at c
  simp at c

theorem appears (i : Fin m) :
    (pt i.succ false,pt 0 false) ∈ boxAt (after m) i := by
  apply (pair ..).mpr
  exact ⟨(hub m).2,listed.mpr ⟨(post ..).mpr (.inr ((pre ..).mpr ⟨i,rfl,.inr rfl⟩)),
    tailColor i⟩⟩

/-- All m nonfree pair keys indexed by these distinct tail colors go from
empty to nonempty, with no change to their incident arcs. -/
theorem burst (m : ℕ) :
    let G := before m
    let H := flip G (edge m)
    Single G ∧ Single H ∧ Degree G 2 ∧ Degree H 2 ∧
    Function.Injective (fun i : Fin m => pt i.succ true) ∧
    ∀ i : Fin m, boxAt G i = ∅ ∧ (pt i.succ false,pt 0 false) ∈ G ∧
      (pt i.succ false,pt 0 false) ∈ boxAt H i := by
  dsimp only
  rw [toggle]
  have sub : before m ⊆ after m := subset_insert ..
  refine ⟨fun _ _ a b => directed m (sub a) (sub b),directed m,?_,degree m,?_,
    fun i => ⟨empty_old i,(pre ..).mpr ⟨i,rfl,.inr rfl⟩,appears i⟩⟩
  · intro x
    apply le_trans _ (degree m x)
    exact card_le_card fun y k => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp k).2⟩
  · intro i j h
    simpa using h
end DynamicSpanners.Align.Burst
