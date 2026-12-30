import Returns
set_option autoImplicit false
namespace Bridge.Clean
variable {X P V : Type} {s : List X} {h : Nat}

/-- Choose the largest remaining rank and discard its earlier neighbors.
The rank need not be injective. -/
theorem sparseSelection (R : X → X → Prop) (rank : X → Nat) (nd : s.Nodup)
    (order : ∀ u v, R u v → rank v < rank u)
    (small : ∀ u ∈ s, count s (R u) < h) :
    ∃ l : List X, l.Nodup ∧ l ⊆ s ∧ s.length ≤ h*l.length ∧ ∀ u ∈ l, ∀ v ∈ l, ¬ R u v := by
  suffices ∀ n, s.length ≤ n → ∃ l : List X, l.Nodup ∧ l ⊆ s ∧ s.length ≤ h*l.length ∧
      ∀ u ∈ l, ∀ v ∈ l, ¬ R u v from this _ (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    intro bound
    by_cases empty : s = []
    · subst s; exact ⟨[],by simp,by simp,by simp,by simp⟩
    obtain ⟨_,_,u,hu,maximal⟩ := ends s rank empty
    let drop := fun v => v = u ∨ R u v
    let t := select s (fun v => ¬ drop v)
    have split : count s drop + t.length = s.length := part s drop
    have lower : 0 < count s drop :=
      List.length_pos_of_mem (show u ∈ select s drop from sel.mpr ⟨hu,.inl rfl⟩)
    have upper : count s drop ≤ h := by
      have cover : select s drop ⊆ u :: select s (R u) := by
        intro v hv
        obtain ⟨a,b⟩ := sel.mp hv
        exact List.mem_cons.mpr (b.imp_right (fun e => sel.mpr ⟨a,e⟩))
      have le := (sub.nodup nd).length_le_of_subset cover
      rw [List.length_cons] at le
      exact Nat.le_trans le (small u hu)
    have sublist : t.Sublist s := sub
    obtain ⟨l,nl,lt,sz,good⟩ := ih t.length (by omega) (sublist.nodup nd)
      (fun x hx => Nat.lt_of_le_of_lt (mono sublist) (small x (sublist.subset hx))) (Nat.le_refl _)
    have info : ∀ x ∈ l, x ∈ s ∧ ¬ drop x := fun x hx => sel.mp (lt hx)
    refine ⟨u::l,List.nodup_cons.mpr ⟨fun a => (info u a).2 (.inl rfl),nl⟩,
      List.cons_subset.mpr ⟨hu,fun _ a => (info _ a).1⟩,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]; omega
    intro a ha b hb e
    rcases List.mem_cons.mp ha with ea|ea
    · subst a
      rcases List.mem_cons.mp hb with eb|eb
      · subst b; exact Nat.lt_irrefl _ (order _ _ e)
      exact (info _ eb).2 (.inr e)
    rcases List.mem_cons.mp hb with eb|eb
    · subst b
      exact Nat.not_lt.mpr (maximal _ (info a ea).1).2 (order _ _ e)
    exact good _ ea _ eb e

variable {E : Edge P V} {rows : Rows P V} {labels : List P} {vertices : List V} {g k : Nat}

noncomputable def hot (E : Edge P V) (s : Rows P V) (k g h : Nat) :=
  count s (fun u => h ≤ count s (conflict E k g u))

noncomputable def pairs (E : Edge P V) (s : Rows P V) (k g : Nat) :=
  select (square s) (fun z => conflict E k g z.1 z.2)

theorem conflictOrder (d : Data E rows labels vertices) (u v : P × V)
    (c : conflict E k g u v) :
    ix E rows v.1 v.2 < ix E rows u.1 u.2 := by
  rw [← c.1]
  exact d.rise c.2.1

theorem Data.chooseSafe (d : Data E rows labels vertices) (free : Free E All k) (g h : Nat) :
    ∃ K : P → V → Prop, NoBypass (restrict E K) g ∧
      rows.length ≤ h*(retained rows K).length + hot E rows k g h := by
  let R := conflict E k g
  let test := fun u => h ≤ count rows (R u)
  let t := select rows (fun u => ¬ test u)
  have sublist : t.Sublist rows := sub
  obtain ⟨l,nl,lt,size,indep⟩ := sparseSelection R (fun z => ix E rows z.1 z.2)
    (sublist.nodup d.nd) (conflictOrder d)
    (fun u hu => Nat.lt_of_le_of_lt (mono sublist) (Nat.lt_of_not_ge (sel.mp hu).2))
  let K := fun p x => (p,x) ∈ l
  have cover : l ⊆ retained rows K := fun _ m => sel.mpr ⟨sublist.subset (lt m),m⟩
  have le := Nat.le_trans size (Nat.mul_le_mul_left h (nl.length_le_of_subset cover))
  have sum : hot E rows k g h + t.length = rows.length := part rows test
  exact ⟨K,restrictedSafe d.sys.orders free K (fun _ _ a b => indep _ a _ b),by omega⟩

theorem hotBound (nd : rows.Nodup) (E : Edge P V) (k g h : Nat) :
    hot E rows k g h * h ≤ (pairs E rows k g).length := by
  apply minimum (pairs E rows k g) Prod.fst _ h (sub.nodup nd)
  intro x hx
  obtain ⟨mem,big⟩ := sel.mp hx
  apply Nat.le_trans big
  apply cardMap (f := fun y => (x,y)) (sub.nodup nd)
  · intro y hy
    obtain ⟨my,c⟩ := sel.mp hy
    exact sel.mpr ⟨sel.mpr ⟨inSquare.mpr ⟨mem,my⟩,c⟩,rfl⟩
  exact fun _ _ _ _ eq => (Prod.mk.inj eq).2

end Bridge.Clean
