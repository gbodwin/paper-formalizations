import Alter
set_option autoImplicit false
namespace Bridge.Clean
variable {X : Type} {s t : List X} {good : List X → Prop}

def sublists : List X → List (List X)
  | [] => [[]]
  | x :: xs => sublists xs ++ (sublists xs).map (List.cons x)

theorem enumAll (sublist : t.Sublist s) : t ∈ sublists s := by
  induction sublist with
  | slnil => simp [sublists]
  | cons _ _ ih => exact List.mem_append.mpr (.inl ih)
  | cons_cons _ _ ih => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))

theorem enumOnly (mem : t ∈ sublists s) : t.Sublist s := by
  induction s generalizing t with
  | nil => simp [sublists] at mem; subst t; exact List.Sublist.refl _
  | cons x s ih =>
    rw [sublists] at mem
    rcases List.mem_append.mp mem with h|h
    · exact (ih h).cons _
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact (ih hu).cons_cons _

theorem enumND (nd : s.Nodup) : (sublists s).Nodup := by
  induction s with
  | nil => simp [sublists]
  | cons x s ih =>
    obtain ⟨hx,tail⟩ := List.nodup_cons.mp nd
    refine List.nodup_append.mpr ⟨ih tail,mapDistinct (ih tail)
      (fun _ _ _ _ e => (List.cons.inj e).2),?_⟩
    intro a ha b hb eq; subst b
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact hx ((enumOnly ha).subset (by simp))

def critical (good : List X → Prop) (t : List X) :=
  ¬ good t ∧ ∀ u : List X, u.Sublist t → u.length < t.length → good u

noncomputable def catalog (s : List X) (good : List X → Prop) :=
  select (sublists s) (critical good)

noncomputable def masks (s : List X) (good : List X → Prop) :=
  (catalog s good).map (fun u x => x ∈ u)

theorem criticalBelow (bad : ¬ good s) :
    ∃ t, t.Sublist s ∧ critical good t := by
  suffices ∀ n, s.length ≤ n → ∃ t, t.Sublist s ∧ critical good t from this _ (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    intro le
    by_cases min : ∀ u : List X, u.Sublist s → u.length < s.length → good u
    · exact ⟨s,List.Sublist.refl _,bad,min⟩
    apply Classical.byContradiction
    intro fail
    apply min
    intro u us lt
    apply Classical.byContradiction
    intro h
    obtain ⟨t,tu,c⟩ := ih u.length (by omega) h (Nat.le_refl _)
    exact fail ⟨t,tu.trans us,c⟩

theorem masksCover (empty : good []) (s : List X) : Cover s good (masks s good) := by
  constructor
  · intro R h
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨sublist,bad,_⟩ := sel.mp mem
    have ne : t ≠ [] := fun e => bad (e.symm ▸ empty)
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨x,(enumOnly sublist).subset hx,hx⟩
  intro u us clear
  apply Classical.byContradiction
  intro bad
  obtain ⟨v,vu,c⟩ := criticalBelow bad
  exact clear (fun x => x ∈ v)
    (List.mem_map.mpr ⟨v,sel.mpr ⟨enumAll (vu.trans us),c⟩,rfl⟩)
    (fun _ _ h => vu.subset h)

theorem masksLarge {m : Nat} (nd : s.Nodup)
    (big : ∀ t : List X, t.Sublist s → ¬ good t → m ≤ t.length) :
    ∀ R ∈ masks s good, m ≤ count s R := by
  intro R h
  obtain ⟨t,mem,rfl⟩ := List.mem_map.mp h
  obtain ⟨enum,bad,_⟩ := sel.mp mem
  have ts := enumOnly enum
  exact Nat.le_trans (big t ts bad)
    ((ts.nodup nd).length_le_of_subset (fun _ ht => sel.mpr ⟨ts.subset ht,ht⟩))

end Bridge.Clean
