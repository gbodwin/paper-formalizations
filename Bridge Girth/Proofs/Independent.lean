import WingCount
set_option autoImplicit false
namespace Bridge.Clean.Fan
variable {X : Type} {t l : List X} {A B : X → X → Prop}

def conflict (A B : X → X → Prop) (i j : X) := A i j ∨ B i j ∨ A j i ∨ B j i

theorem conflict.symm {i j : X} (h : conflict A B i j) : conflict A B j i := by
  rcases h with a|a|a|a
  · exact .inr (.inr (.inl a))
  · exact .inr (.inr (.inr a))
  · exact .inl a
  exact .inr (.inl a)

def sparse (t : List X) (A : X → X → Prop) :=
  ∀ l : List X, l ⊆ t → l.Nodup → (pairsIn l A).length ≤ 2*l.length

theorem smallStar (ha : sparse t A) (hb : sparse t B)
    (nd : l.Nodup) (lt : l ⊆ t) (pos : 0 < l.length) :
    ∃ i ∈ l, count l (fun j => i=j ∨ conflict A B i j) ≤ 9 := by
  let q := pairsIn l A ++ pairsIn l B
  let r := q ++ q.map Prod.swap
  have size : r.length ≤ 8*l.length := by
    simp only [r,q,List.length_append,List.length_map]
    have := ha _ lt nd
    have := hb _ lt nd
    omega
  obtain ⟨i,hi,deg⟩ : ∃ i ∈ l, mass r Prod.fst i ≤ 8 := by
    apply Classical.byContradiction
    intro no
    have := minimum r Prod.fst l 9 nd
      (fun i m => Nat.lt_of_not_ge (fun le => no ⟨i,m,le⟩))
    omega
  have edge : ∀ a ∈ l, ∀ b ∈ l, A a b ∨ B a b → (a,b) ∈ q := by
    intro a x b y h
    exact List.mem_append.mpr (h.imp
      (fun z => sel.mpr ⟨inSquare.mpr ⟨x,y⟩,z⟩)
      (fun z => sel.mpr ⟨inSquare.mpr ⟨x,y⟩,z⟩))
  let neighbors := (select r (fun z => z.1=i)).map Prod.snd
  have incl : select l (fun j => i=j ∨ conflict A B i j) ⊆ i::neighbors := by
    intro j m
    obtain ⟨hj,h⟩ := sel.mp m
    apply List.mem_cons.mpr
    rcases h with e|c
    · exact .inl e.symm
    right
    refine List.mem_map.mpr ⟨(i,j),sel.mpr ⟨List.mem_append.mpr ?_,rfl⟩,rfl⟩
    rcases c with z|z|z
    · exact .inl (edge _ hi _ hj (.inl z))
    · exact .inl (edge _ hi _ hj (.inr z))
    exact .inr (List.mem_map.mpr ⟨(j,i),edge _ hj _ hi z,rfl⟩)
  refine ⟨i,hi,Nat.le_trans ((sub.nodup nd).length_le_of_subset incl) ?_⟩
  rw [List.length_cons,show neighbors.length = mass r Prod.fst i from List.length_map _]
  omega

theorem independent {l : List X} (ha : sparse t A) (hb : sparse t B)
    (nd : l.Nodup) (lt : l ⊆ t) :
    ∃ u : List X, u ⊆ l ∧ u.Nodup ∧ l.length ≤ 9*u.length ∧
      ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬ conflict A B i j := by
  by_cases pos : 0 < l.length
  · obtain ⟨i,m,deg⟩ := smallStar ha hb nd lt pos
    let bad := fun j => i=j ∨ conflict A B i j
    let rest := select l (fun j => ¬ bad j)
    have gt : 0 < count l bad := List.length_pos_of_mem (sel.mpr ⟨m,.inl rfl⟩)
    have ss : count l bad + rest.length = l.length := part l bad
    have less : rest.length < l.length := by omega
    obtain ⟨u,s,n,b,g⟩ := independent ha hb (l := rest) (sub.nodup nd)
      (fun _ h => lt (sel.mp h).1)
    have no : ∀ j ∈ u, ¬ bad j := fun _ h => (sel.mp (s h)).2
    refine ⟨i::u,List.cons_subset.mpr ⟨m,fun _ h => (sel.mp (s h)).1⟩,
      List.nodup_cons.mpr ⟨fun p => no _ p (.inl rfl),n⟩,?_,?_⟩
    · change count l bad ≤ 9 at deg
      rw [List.length_cons]; omega
    intro a p j q ne e
    rcases List.mem_cons.mp p with rfl|y <;> rcases List.mem_cons.mp q with rfl|z
    · exact ne rfl
    · exact no _ z (.inr e)
    · exact no _ y (.inr e.symm)
    exact g _ y _ z ne e
  exact ⟨[],by simp,by simp,by rw [List.length_nil]; omega,by simp⟩
termination_by l.length
decreasing_by exact less
end Bridge.Clean.Fan
