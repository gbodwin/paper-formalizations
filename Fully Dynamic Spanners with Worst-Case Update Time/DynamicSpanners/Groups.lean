import DynamicSpanners.Partial

namespace DynamicSpanners
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def combine : List (Graph V) → Graph V
  | [] => ∅
  | g :: gs => g ∪ combine gs

def Packed (s : ℕ) : List (Graph V) → Prop
  | [] => True
  | g :: gs => Degree g s ∧ Disjoint g (combine gs) ∧ Packed s gs

def put (s : ℕ) (e : V × V) : List (Graph V) → List (Graph V)
  | [] => []
  | g :: gs => if (out g e.1).card < s then insert e g :: gs else g :: put s e gs

def dropArc (e : V × V) : List (Graph V) → List (Graph V)
  | [] => []
  | g :: gs => if e ∈ g then g.erase e :: gs else g :: dropArc e gs

inductive Change : List (Graph V) → List (Graph V) → Prop
  | head (g : Graph V) (gs : List (Graph V)) (e : V × V) : Change (g :: gs) (insert e g :: gs)
  | tail {gs hs} (g : Graph V) : Change gs hs → Change (g :: gs) (g :: hs)

variable {gs hs : List (Graph V)} {s : ℕ} {e : V × V}

omit [Fintype V] in
theorem Change.length (h : Change gs hs) : gs.length = hs.length := by
  induction h with
  | head => rfl
  | tail _ _ ih => simp [ih]

theorem out_add {g : Graph V} (h : Degree g s) (room : (out g e.1).card < s) :
    Degree (insert e g) s := by
  obtain ⟨u,v⟩ := e
  intro x
  by_cases eq : x = u
  · subst x
    have eq : out (insert (u,v) g) u = insert v (out g u) := by ext; simp [out]
    rw [eq]
    exact (card_insert_le ..).trans room
  · have same : out (insert (u,v) g) x = out g x := by ext; simp [out, eq]
    rw [same]
    exact h x

theorem out_union {g h : Graph V} (dis : Disjoint g h) (x : V) :
    (out (g ∪ h) x).card = (out g x).card + (out h x).card := by
  have eq : out (g ∪ h) x = out g x ∪ out h x := by ext; simp [out]
  rw [eq, card_union_of_disjoint]
  exact disjoint_left.mpr fun y a b =>
    disjoint_left.mp dis (mem_filter.mp a).2 (mem_filter.mp b).2

/-- Fill a hole in the first group with space. Previously placed arcs never move. -/
theorem put_spec (p : Packed s gs) (fresh : e ∉ combine gs)
    (room : (out (combine gs) e.1).card < gs.length * s) :
    Packed s (put s e gs) ∧ combine (put s e gs) = insert e (combine gs) ∧
    Change gs (put s e gs) := by
  induction gs with
  | nil => simp at room
  | cons g gs ih =>
    rw [Packed] at p
    rw [combine, mem_union, not_or] at fresh
    rw [put]
    split
    next lt =>
      rw [Packed, combine, insert_union]
      exact ⟨⟨out_add p.1 lt, disjoint_insert_left.mpr ⟨fresh.2,p.2.1⟩,p.2.2⟩,rfl,.head ..⟩
    next full =>
      rw [combine, out_union p.2.1, List.length_cons, Nat.succ_mul] at room
      obtain ⟨q,eq,c⟩ := ih p.2.2 fresh.2 (by omega)
      rw [Packed,combine,eq,union_insert]
      exact ⟨⟨p.1,disjoint_insert_right.mpr ⟨fresh.1,p.2.1⟩,q⟩,rfl,.tail _ c⟩

theorem drop_spec (p : Packed s gs) (old : e ∈ combine gs) :
    Packed s (dropArc e gs) ∧ combine (dropArc e gs) = (combine gs).erase e ∧
    Change (dropArc e gs) gs := by
  induction gs with
  | nil => simp [combine] at old
  | cons g gs ih =>
    rw [Packed] at p
    rw [combine,mem_union] at old
    rw [dropArc]
    split
    next yes =>
      have hn := disjoint_left.mp p.2.1 yes
      rw [Packed,combine,combine]
      refine ⟨⟨?_,p.2.1.mono_left (erase_subset ..),p.2.2⟩,?_,?_⟩
      · intro x
        apply le_trans _ (p.1 x)
        exact card_le_card fun y h => mem_filter.mpr
          ⟨mem_univ _,(mem_erase.mp (mem_filter.mp h).2).2⟩
      · ext x
        simp only [mem_union, mem_erase]
        grind
      · have c := Change.head (g.erase e) gs e
        rw [insert_erase yes] at c
        exact c
    next no =>
      obtain ⟨q,eq,c⟩ := ih p.2.2 (old.resolve_left no)
      rw [Packed,combine,combine,eq]
      refine ⟨⟨p.1,p.2.1.mono_right (erase_subset ..),q⟩,?_,.tail _ c⟩
      ext x
      simp only [mem_union,mem_erase]
      grind

def remnant (d : ℕ) (gs : List (Graph V)) := combine (gs.map (B d))
def emitAll (m : Mode) (S : Finset V) (gs : List (Graph V)) :=
  combine (gs.map fun g => m.emit g S)

theorem grouped (m : Mode) (d : ℕ) (S : Finset V) (hit : ∀ g ∈ gs, Hits g S d) :
    Partial m.k (gs.length*d) (gs.length * m.cost (Fintype.card V) S.card)
      (combine gs) (emitAll m S gs) (remnant d gs) := by
  induction gs with
  | nil =>
    simp only [emitAll, remnant, List.map_nil, combine, List.length_nil, Nat.zero_mul]
    refine ⟨fun _ _ a => a,fun _ _ a => a,fun _ _ a => .inl a,le_rfl,?_⟩
    intro x
    simp [out]
  | cons g gs ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.succ_mul, Nat.add_comm,
        Nat.add_comm (gs.length * m.cost _ _)]
    exact (partialAt m g S d (hit _ (List.mem_cons_self ..))).union
      (ih fun x h => hit x (List.mem_cons_of_mem _ h))

omit [Fintype V] in
theorem diff_union (g h t : Graph V) :
    ((g ∪ t) \ (h ∪ t)).card ≤ (g \ h).card := by
  apply card_le_card
  intro x
  simp only [mem_sdiff,mem_union]
  grind

theorem Change.recourse (c : Change gs hs) (d : ℕ) :
    (remnant d hs \ remnant d gs).card ≤ 2 ∧ (remnant d gs \ remnant d hs).card ≤ 2 := by
  induction c with
  | head g gs e =>
    obtain ⟨u,v⟩ := e
    have h := B_insert g d u v
    exact ⟨(diff_union _ _ (remnant d gs)).trans h.1,(diff_union _ _ (remnant d gs)).trans h.2⟩
  | @tail gs hs g _ ih =>
    change ((B d g ∪ remnant d hs) \ (B d g ∪ remnant d gs)).card ≤ 2 ∧
      ((B d g ∪ remnant d gs) \ (B d g ∪ remnant d hs)).card ≤ 2
    rw [union_comm (B d g), union_comm (B d g)]
    exact ⟨(diff_union ..).trans ih.1,(diff_union ..).trans ih.2⟩

end DynamicSpanners
