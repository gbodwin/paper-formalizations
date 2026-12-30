import Routes
set_option autoImplicit false
namespace Bridge.Clean
variable {P V : Type} {E : Edge P V} {s : Rows P V} {ps : List P} {vs : List V}
    {r : P} {x y z : V} {m n g L : Nat}

/-- This is required only on the cuts to be counted. Only short demands
spanning this particular edge have to be protected. -/
def Guard (E : Edge P V) (L g : Nat) (r : P) (x y : V) : Prop :=
  NextEdge E r x y ∧
  ∀ u v, (u = x ∨ E r u x) → (v = y ∨ E r y v) →
    (∃ l, l ≤ L ∧ Route (unionNet E) u v l) →
    ∀ m, m < g → ∀ w : Nat → V, w 0 = u → w m = v →
      (∀ i, i < m → unionNet E (w i) (w (i+1))) →
      ∃ i, i < m ∧ (w i,w (i+1)) = (x,y)

noncomputable def protectedCount (E : Edge P V) (s : Rows P V) (L g : Nat) :=
  count s (fun z => ∃ y, Guard E L g z.1 z.2 y)

theorem Data.guard (d : Data E s ps vs) (safe : NoBypass E g)
    (edge : NextEdge E r x y) : Guard E L g r x y := by
  classical
  refine ⟨edge,?_⟩
  intro u v src dst _ m small w w0 wm walk
  apply Classical.byContradiction
  intro avoid
  let left := fun z => z = x ∨ E r z x
  let right := fun z => z = y ∨ E r y z
  have order : ∀ a b, left a → right b → E r a b := by
    intro a b lo hi
    have up : E r a y := lo.elim (fun eq => eq.symm ▸ edge.1)
      (fun h => d.sys.trans h edge.1)
    exact hi.elim (fun eq => eq.symm ▸ up) (fun h => d.sys.trans up h)
  let e := fun i => if h : i < m then Classical.choose (walk i h) else r
  have steps : ∀ i, i < m → NextEdge E (e i) (w i) (w (i+1)) := by
    intro i hi; simp only [e,dite_eq_left hi]; exact Classical.choose_spec (walk i hi)
  apply Nat.not_le_of_lt small
  apply detour (e := e) (v := w) d.sys.orders safe order (w0.symm ▸ src)
    (wm.symm ▸ dst) (fun i hi => (steps i hi).1)
  intro i hi eq
  have step := steps i hi
  rw [eq] at step
  have dich : ∀ a, inc s r a → left a ∨ right a := by
    intro a ha
    by_cases ex : a = x
    · exact .inl (.inl ex)
    rcases d.sys.total ha (d.sys.support edge.1).1 ex with h|h
    · exact .inl (.inr h)
    by_cases ey : a = y
    · exact .inr (.inl ey)
    rcases d.sys.total ha (d.sys.support edge.1).2 ey with j|j
    · exact False.elim (edge.2 ⟨a,h,j⟩)
    exact .inr (.inr j)
  rcases dich _ (d.sys.support step.1).1 with a|a
  · rcases dich _ (d.sys.support step.1).2 with b|b
    · exact .inl b
    exfalso
    rcases a with ax|ax
    · rcases b with by'|by'
      · exact avoid ⟨i,hi,Prod.ext ax by'⟩
      · exact step.2 ⟨y,by rw [ax]; exact edge.1,by'⟩
    exact step.2 ⟨x,ax,order x _ (.inl rfl) b⟩
  exact .inr a

theorem Data.successor (d : Data E s ps vs) (e : E r x y) :
    ∃ z, NextEdge E r x z := by
  suffices ∀ a, ix E s r y ≤ a → ∃ z, NextEdge E r x z from this _ (Nat.le_refl _)
  intro a
  induction a using Nat.strongRecOn generalizing y with
  | ind a ih =>
    intro le
    by_cases h : ∃ z, E r x z ∧ E r z y
    · obtain ⟨z,left,right⟩ := h
      exact ih _ (Nat.lt_of_lt_of_le (d.rise right) le) left (Nat.le_refl _)
    exact ⟨y,e,h⟩

theorem Data.guardCount (d : Data E s ps vs) (safe : NoBypass E g) (L : Nat) :
    s.length ≤ protectedCount E s L g + ps.length := by
  let test := fun z : P × V => ∃ y, Guard E L g z.1 z.2 y
  have loss : count s (fun z => ¬ test z) ≤ ps.length := by
    apply cardMap (f := Prod.fst) (sub.nodup d.nd) ps (fun z h => d.row z (sel.mp h).1)
    rintro ⟨a,u⟩ hu ⟨b,v⟩ hv eq
    change a = b at eq; subst b
    obtain ⟨pu,nu⟩ := sel.mp hu
    obtain ⟨pv,nv⟩ := sel.mp hv
    by_cases same : u = v
    · exact Prod.ext rfl same
    exfalso
    rcases d.sys.total (p := a) (x := u) (y := v) pu pv same with e|e
    · obtain ⟨z,f⟩ := d.successor e
      exact nu ⟨z,d.guard safe f⟩
    obtain ⟨z,f⟩ := d.successor e
    exact nv ⟨z,d.guard safe f⟩
  exact Nat.le_trans (Nat.le_of_eq (part s test).symm) (Nat.add_le_add_left loss _)

theorem ends {X : Type} (l : List X) (f : X → Nat) (hp : l ≠ []) :
    ∃ a ∈ l, ∃ b ∈ l, ∀ c ∈ l, f a ≤ f c ∧ f c ≤ f b := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    by_cases e : l = []
    · subst l; exact ⟨x,by simp,x,by simp,by simp⟩
    obtain ⟨a,ha,b,hb,h⟩ := ih e
    let lo := if f a ≤ f x then a else x
    let hi := if f x ≤ f b then b else x
    refine ⟨lo,by unfold lo; split <;> simp [ha],hi,by unfold hi; split <;> simp [hb],?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with eq|mem
    · subst c; unfold lo hi; split <;> split <;> omega
    have := h c mem
    unfold lo hi; split <;> split <;> omega

end Bridge.Clean
