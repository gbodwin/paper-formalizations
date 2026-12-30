import Local
set_option autoImplicit false
namespace Bridge.Clean
variable {P V : Type} {E : Edge P V} {s t : Rows P V} {ps : List P} {vs : List V}
  {L g : Nat} {next : P × V → V}

theorem Data.tags (d : Data E s ps vs) (L : Nat) :
    ∃ tags : List (P × Nat), tags.length*L ≤ ps.length*L + s.length ∧
      ∀ x ∈ s, tag s Prod.fst (along E) L x ∈ tags := by
  refine ⟨ps.map (fun q => (q,0)) ++ extra s Prod.fst L ps,?_,?_⟩
  · rw [List.length_append,List.length_map,Nat.add_mul]
    exact Nat.add_le_add_left (extraCount ps d.labels s Prod.fst L) _
  intro x hx
  apply List.mem_append.mpr
  by_cases eq : pos s (along E) x / L = 0
  · exact .inl (List.mem_map.mpr ⟨x.1,d.row x hx,Prod.ext rfl eq.symm⟩)
  have le : pos s (along E) x ≤ mass s Prod.fst x.1 :=
    weaker (fun _ _ r => (rowSide d.sys).same r)
  have le' := Nat.div_le_div_right (c := L) le
  have positive := Nat.pos_of_ne_zero eq
  exact .inr (List.mem_flatMap.mpr ⟨x.1,d.row x hx,List.mem_map.mpr
    ⟨pos s (along E) x / L - 1, List.mem_range.mpr (by omega),
      Prod.ext rfl (show pos s (along E) x / L - 1 + 1 = pos s (along E) x / L by omega)⟩⟩)

def serves (E : Edge P V) (next : P × V → V) (d : V × V) (z : P × V) :=
  (d.1 = z.2 ∨ E z.1 d.1 z.2) ∧ (d.2 = next z ∨ E z.1 (next z) d.2)

def usable (vs : List V) (E : Edge P V) (L : Nat) (d : V × V) :=
  (d.1 ∈ vs ∧ d.2 ∈ vs) ∧ ∃ l, l ≤ L ∧ Route (unionNet E) d.1 d.2 l

theorem Data.group (d : Data E s ps vs) (posL : 0 < L)
    (ok : ∀ x ∈ t, NextEdge E x.1 x.2 (next x))
    {b : P × Nat} (same : ∀ x ∈ t, tag s Prod.fst (along E) L x = b)
    (has : t ≠ []) :
    ∃ pair, usable vs E L pair ∧ ∀ x ∈ t, serves E next pair x := by
  obtain ⟨u,hu,v,hv,both⟩ := ends t (fun z => ix E s z.1 z.2) has
  have eq : ∀ x ∈ t, x.1 = v.1 := fun x hx => (Prod.mk.inj ((same x hx).trans (same v hv).symm)).1
  have first := (ok u hu).1
  have last := (ok v hv).1
  rw [eq u hu] at first
  have left := (d.sys.support first).1
  have right := (d.sys.support last).2
  have between : ∀ x ∈ t, (u.2 = x.2 ∨ E v.1 u.2 x.2) ∧ (x.2 = v.2 ∨ E v.1 x.2 v.2) := by
    intro x hx
    have e := (ok x hx).1
    rw [eq x hx] at e
    have h := both x hx
    rw [eq u hu,eq x hx] at h
    exact ⟨d.compareIx left (d.sys.support e).1 h.1,
      d.compareIx (d.sys.support e).1 (d.sys.support last).1 h.2⟩
  refine ⟨(u.2,next v),⟨⟨d.col (v.1,u.2) left,d.col (v.1,next v) right⟩,?_⟩,?_⟩
  · have le : ix E s v.1 v.2 < ix E s v.1 u.2 + L := by
      have div : ix E s u.1 u.2 / L = ix E s v.1 v.2 / L :=
        (Prod.mk.inj ((same u hu).trans (same v hv).symm)).2
      rw [eq u hu] at div
      have a := Nat.lt_mul_div_succ (ix E s v.1 v.2) posL
      rw [← div,Nat.mul_add,Nat.mul_one] at a
      have := Nat.mul_div_le (ix E s v.1 u.2) L
      omega
    rcases (between v hv).1 with same'|before
    · refine ⟨1,posL,Route.single ⟨v.1,?_⟩⟩
      change NextEdge E v.1 u.2 (next v)
      rw [same']; exact ok v hv
    obtain ⟨l,_,bound,path⟩ := d.connect before
      (show ix E s v.1 v.2 ≤ ix E s v.1 u.2 + (L-1) by omega)
    exact ⟨l+1,by omega,path.join (Route.single ⟨v.1,ok v hv⟩)⟩
  intro x hx
  unfold serves
  rw [eq x hx]
  refine ⟨(between x hx).1,?_⟩
  rcases (between x hx).2 with same'|before
  · have h : x = v := Prod.ext (eq x hx) same'
    subst x; exact .inl rfl
  have nx := ok x hx
  rw [eq x hx] at nx
  right
  by_cases same' : next x = v.2
  · rw [same']; exact last
  rcases d.sys.total (d.sys.support nx.1).2 (d.sys.support last).1 same' with f|f
  · exact d.sys.trans f last
  exact False.elim (nx.2 ⟨v.2,before,f⟩)

theorem Data.groups (d : Data E s ps vs) (posL : 0 < L)
    (ok : ∀ x ∈ t, NextEdge E x.1 x.2 (next x))
    (tags : List (P × Nat)) :
    ∃ D : List (V × V), D.length ≤ tags.length ∧ (∀ a ∈ D, usable vs E L a) ∧
      ∀ x ∈ t, tag s Prod.fst (along E) L x ∈ tags → ∃ a ∈ D, serves E next a x := by
  induction tags with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons b tags ih =>
    obtain ⟨D,size,fit,cover⟩ := ih
    let group := select t (fun x => tag s Prod.fst (along E) L x = b)
    by_cases empty : group = []
    · refine ⟨D,by simp; omega,fit,?_⟩
      intro x hx h
      rcases List.mem_cons.mp h with e|e
      · have g : x ∈ group := sel.mpr ⟨hx,e⟩
        simp [empty] at g
      exact cover x hx e
    obtain ⟨a,ha,w⟩ := d.group (next := next) (b := b) posL
      (fun x hx => ok x (sel.mp hx).1) (fun x hx => (sel.mp hx).2) empty
    refine ⟨a::D,by simp [size],?_,?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with e|e
      · subst c; exact ha
      exact fit c e
    intro x hx h
    rcases List.mem_cons.mp h with e|e
    · exact ⟨a,by simp,w x (sel.mpr ⟨hx,e⟩)⟩
    obtain ⟨c,hc,t'⟩ := cover x hx e
    exact ⟨c,List.mem_cons_of_mem _ hc,t'⟩
end Bridge.Clean
