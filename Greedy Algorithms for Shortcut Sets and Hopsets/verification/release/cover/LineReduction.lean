import ComponentWork

/- Standalone semantic interface. Paths list all vertices except the final
endpoint. An original walk may enter the same component many times in
succession. The transferred bound counts each uncovered label once. -/
namespace ShortcutRAM.Components
variable {V : Type} {G D : V → V → Prop} {s t u : V} {xs ys : List V}

inductive Walk (G : V → V → Prop) : V → V → List V → Prop
  | stop (x : V) : Walk G x x []
  | step {x y z : V} {tail : List V} : G x y → Walk G y z tail → Walk G x z (x::tail)

def Reaches (G : V → V → Prop) (s t : V) := ∃ xs, Walk G s t xs

theorem Walk.cat (h : Walk G s t xs) (k : Walk G t u ys) : Walk G s u (xs++ys) := by
  induction h with
  | stop => exact k
  | step he _ ih => exact .step he (ih k)

theorem Reaches.trans (h : Reaches G s t) (k : Reaches G t u) : Reaches G s u := by
  obtain ⟨_,p⟩ := h
  obtain ⟨_,q⟩ := k
  exact ⟨_,p.cat q⟩

def Same (G : V → V → Prop) (x y : V) := Reaches G x y ∧ Reaches G y x
theorem same_self (G : V → V → Prop) (s : V) : Same G s s :=
  ⟨⟨[],.stop s⟩,⟨[],.stop s⟩⟩

/-- Local description of the line graph on the very same label universe.
There is no acyclicity or path-coverage premise. -/
structure Lines (G D : V → V → Prop) where
  first : V → V
  last : V → V
  pos : V → Nat
  classify : ∀ s t, first s = first t ↔ Same G s t
  startInside : ∀ s, Same G (first s) s
  endInside : ∀ s, Same G s (last s)
  line : ∀ s, ∃ xs, Walk D (first s) (last s) xs ∧
    ∀ v, first v = first s → v ∈ xs ∨ v = last s
  cross : ∀ s t, G s t → first s ≠ first t → D (last s) (first t)
  origin : ∀ a b, D a b → (first a = first b ∧ pos a < pos b) ∨
    ∃ s t, G s t ∧ first s ≠ first t ∧ a = last s ∧ b = first t

theorem Lines.simulate (p : Lines G D) (w : Walk D s t xs) : Reaches G s t := by
  induction w with
  | stop x => exact ⟨[],.stop x⟩
  | @step x y z tail e rest ih =>
    apply Reaches.trans (t:=y) _ ih
    rcases p.origin x y e with ⟨a,_⟩|⟨i,j,h,_,rfl,rfl⟩
    · exact ((p.classify _ _).mp a).1
    exact (p.endInside i).2.trans ((show Reaches G i j from ⟨_,.step h (.stop j)⟩).trans
      (p.startInside j).2)

theorem Lines.increasing (p : Lines G D) (w : Walk D s t xs) (back : Reaches G t s) :
    s = t ∨ p.pos s < p.pos t := by
  induction w with
  | stop => exact Or.inl rfl
  | @step x y z tail e q ih =>
    have forward := p.simulate (.step e (.stop y))
    have eq := (p.classify x y).mpr ⟨forward,(p.simulate q).trans back⟩
    have lt : p.pos x < p.pos y := by
      rcases p.origin x y e with ⟨_,h⟩|⟨i,j,_,ne,rfl,rfl⟩
      · exact h
      exact False.elim (ne (((p.classify _ _).mpr (p.endInside i)).trans
        (eq.trans ((p.classify _ _).mpr (p.startInside j)))))
    rcases ih (back.trans forward) with rfl|h
    · exact Or.inr lt
    exact Or.inr (Nat.lt_trans lt h)

theorem Lines.acyclic (p : Lines G D) (f : Reaches D s t) (b : Reaches D t s) : s = t := by
  obtain ⟨_,h⟩ := f
  obtain ⟨_,k⟩ := b
  rcases p.increasing h (p.simulate k) with e|lt
  · exact e
  rcases p.increasing k (p.simulate h) with e|gt
  · exact e.symm
  exact False.elim (Nat.lt_asymm lt gt)

theorem Lines.expand (p : Lines G D) (w : Walk G s t xs) :
    ∃ ys, Walk D (p.first s) (p.last t) ys ∧
      ∀ a, a ∈ xs ∨ a = t → ∀ v, p.first v = p.first a → v ∈ ys ∨ v = p.last t := by
  induction w with
  | stop x =>
    obtain ⟨l,ok,h⟩ := p.line x
    refine ⟨l,ok,fun a ha => ?_⟩
    have e : a=x := by simpa using ha
    subst a;exact h
  | @step x y z tail e rest ih =>
    obtain ⟨l,w,full⟩ := ih
    by_cases eq : p.first x = p.first y
    · rw [eq]
      refine ⟨l,w,fun a ha v hv => ?_⟩
      rcases ha with h|rfl
      · rcases List.mem_cons.mp h with rfl|h
        · have hy : y ∈ tail ∨ y = z := by
            cases rest with
            | stop => exact Or.inr rfl
            | step => exact Or.inl (by simp)
          exact full y hy v (hv.trans eq)
        exact full a (Or.inl h) v hv
      exact full _ (Or.inr rfl) v hv
    obtain ⟨row,ok,all⟩ := p.line x
    refine ⟨_,ok.cat (.step (p.cross x y e eq) w),fun a ha v hv => ?_⟩
    rcases ha with h|rfl
    · rcases List.mem_cons.mp h with rfl|h
      · rcases all v hv with g|g
        · exact Or.inl (List.mem_append_left _ g)
        exact Or.inl (List.mem_append_right _ (List.mem_cons.mpr (Or.inl g)))
      rcases full a (Or.inl h) v hv with g|g
      · exact Or.inl (List.mem_append_right _ (List.mem_cons.mpr (Or.inr g)))
      exact Or.inr g
    rcases full _ (Or.inr rfl) v hv with g|g
    · exact Or.inl (List.mem_append_right _ (List.mem_cons.mpr (Or.inr g)))
    exact Or.inr g

def IsCover (G : V → V → Prop) (n ell : Nat) (cs : List (List V)) :=
  cs.length ≤ ell ∧ cs.Pairwise (fun a b => ∀ x ∈ a, x ∉ b) ∧
  (∀ a ∈ cs, a.Nodup ∧ a.Pairwise (Reaches G)) ∧
  ∀ s t xs, Walk G s t xs → ∀ us : List V, us.Nodup →
    (∀ x ∈ us, (x ∈ xs ∨ x=t) ∧ ∀ a ∈ cs, x ∉ a) → us.length ≤ n/ell

theorem Lines.transport (p : Lines G D) {n ell : Nat} {cs : List (List V)} (h : IsCover D n ell cs) :
    IsCover G n ell cs := by
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro a ha
    obtain ⟨nd,pairs⟩ := h.2.2.1 a ha
    exact ⟨nd,pairs.imp (fun r => by obtain ⟨_,w⟩ := r;exact p.simulate w)⟩
  intro s t xs w us nd hit
  obtain ⟨ys,q,full⟩ := p.expand w
  exact h.2.2.2 _ _ ys q us nd (fun x hx => ⟨full x (hit x hx).1 x rfl,(hit x hx).2⟩)
end ShortcutRAM.Components
