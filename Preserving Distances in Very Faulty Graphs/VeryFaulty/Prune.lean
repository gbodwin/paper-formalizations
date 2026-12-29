import VeryFaulty.Hitting
namespace VeryFaulty.Source
open Finset
variable {V : Type} [DecidableEq V]

/-- Diagonal failures delete vertices. Off-diagonal failures delete arcs,
or both directions when sym is true. -/
def hit (sym : Bool) (e : V × V) (x y : V) : Prop :=
  (e.1 = e.2 ∧ (e.1 = x ∨ e.1 = y)) ∨ (e.1 = x ∧ e.2 = y) ∨
    (sym = true ∧ e.1 = y ∧ e.2 = x)

def alive (R : Rel V) (sym : Bool) (F : Edges V) : Rel V :=
  fun x y => R x y ∧ ∀ e ∈ F, ¬hit sym e x y

def ok (F : Edges V) (x : V) : Prop := (x,x) ∉ F
def prune (R : Rel V) (t : V) (T E : Finset V) : Rel V :=
  fun x y => R x y ∧ x ≠ t ∧ y ∉ T ∧ (y = t → x ∉ E)

def internal (sym : Bool) (t : V) (T E : Finset V) (e : V × V) : Prop :=
  ∃ x ∈ T, ∃ y, (y ∈ T ∨ (y = t ∧ x ∈ E)) ∧ hit sym e x y

noncomputable def rest (sym : Bool) (F : Edges V) (t : V) (T E : Finset V) := by
  classical
  exact F.filter fun e => ¬internal sym t T E e

variable {R Q : Rel V} {sym : Bool} {F : Edges V} {s x y t : V} {T E : Finset V}
  {a b c d L : ℕ}

omit [DecidableEq V] in
theorem ends (p : Path (alive R sym F) s t (d+1)) : ok F s ∧ ok F t := by
  induction d generalizing s with
  | zero =>
    cases p with
    | step h q =>
      cases q
      exact ⟨fun hs => h.2 _ hs (.inl ⟨rfl,.inl rfl⟩),fun ht => h.2 _ ht (.inl ⟨rfl,.inr rfl⟩)⟩
  | succ d ih =>
    cases p with
    | step h q => exact ⟨fun hs => h.2 _ hs (.inl ⟨rfl,.inl rfl⟩),(ih q).2⟩

omit [DecidableEq V] in
theorem recover_step (h : alive (prune R t T E) sym (rest sym F t T E) x y)
    (hx : ok F x) (ht : ok F t) : alive R sym F x y := by
  classical
  obtain ⟨⟨hr,hxt,hy,he⟩,hs⟩ := h
  refine ⟨hr,?_⟩
  rintro ⟨u,v⟩ hf hh
  by_cases hi : internal sym t T E (u,v)
  · obtain ⟨i,hi,j,hj,ha⟩ := hi
    simp only [hit] at ha hh
    unfold ok at hx ht
    grind
  exact hs _ (mem_filter.mpr ⟨hf,hi⟩) hh

omit [DecidableEq V] in
theorem recover_path (p : Path (alive (prune R t T E) sym (rest sym F t T E)) s x a)
    (hs : ok F s) (ht : ok F t) : Path (alive R sym F) s x a ∧ ok F x := by
  induction p with
  | nil => exact ⟨.nil _,hs⟩
  | step h _ ih =>
    have he := recover_step h hs ht
    have h' := ih (fun hy => he.2 _ hy (.inl ⟨rfl,.inr rfl⟩))
    exact ⟨.step he h'.1,h'.2⟩

/-- A predecessor certified at the right distance. -/
def Last (R : Rel V) (s t : V) (E : Finset V) (a : ℕ) : Prop :=
  ∃ x ∈ E, Path R s x a ∧ R x t

def Suffix (R Q : Rel V) (s t x : V) (a : ℕ) : Prop :=
  ∃ b c, Path R s x b ∧ Path Q x t (c+1) ∧ b+c = a

omit [DecidableEq V] in
theorem divergence (hs : s ∈ T) (ht : t ∉ T) (p : Best (alive R sym F) s t (a+1))
    (hn : ¬Last (alive R sym F) s t E a) :
    ∃ x ∈ T, Suffix (alive R sym F) (alive (prune R t T E) sym F) s t x a := by
  have aux {x b} (q : Best (alive R sym F) x t (b+1)) (h : ¬Last (alive R sym F) x t E b) :
      Path (alive (prune R t T E) sym F) x t (b+1) ∨
      ∃ z ∈ T, Suffix (alive R sym F) (alive (prune R t T E) sym F) x t z b := by
    induction b generalizing x with
    | zero =>
      obtain ⟨hx,y,he,hy⟩ := best_tail q
      cases hy.1
      exact .inl (.step ⟨⟨he.1,hx,ht,fun _ hm => h ⟨_,hm,.nil _,he⟩⟩,he.2⟩ (.nil _))
    | succ b ih =>
      obtain ⟨hx,y,he,hy⟩ := best_tail q
      have hn' : ¬ Last (alive R sym F) y t E b := by
        rintro ⟨z,hz,r,hr⟩
        exact h ⟨z,hz,.step he r,hr⟩
      rcases ih hy hn' with r | ⟨z,hz,l,m,u,v,eq⟩
      · by_cases hym : y ∈ T
        · exact .inr ⟨y,hym,1,b,.step he (.nil _),r,by omega⟩
        exact .inl (.step ⟨⟨he.1,hx,hym,fun e => ((best_tail hy).1 e).elim⟩,he.2⟩ r)
      · exact .inr ⟨z,hz,l+1,m,.step he u,v,by omega⟩
  rcases aux p hn with r|h
  · exact ⟨s,hs,0,a,.nil _,r,by omega⟩
  exact h

noncomputable def candidates [Fintype V] (R Q : Rel V) (s t : V) := by
  classical
  exact univ.filter fun x => ∃ d, Best R s t (d+1) ∧ Suffix R Q s t x d

omit [DecidableEq V] in
theorem many [Fintype V] (sub : ∀ ⦃x y⦄, Q x y → R x y)
    (p : Best R s t (a+1)) (r : Path R s x b) (q : Path Q x t (c+1)) (eq : b+c = a) :
    c+1 ≤ (candidates R Q s t).card := by
  classical
  have each (i : ℕ) (hi : i ≤ c) :
      ∃ z, Path R s z (a-i) ∧ Path Q z t (i+1) := by
    induction c generalizing x b with
    | zero => have : i = 0 := by omega
              subst i; simp at eq; subst b; exact ⟨x,r,q⟩
    | succ c ih =>
      by_cases h : i = c+1
      · subst i; rw [show a-(c+1) = b by omega]; exact ⟨x,r,q⟩
      cases q with
      | step he q => exact ih (r.append (sub he)) q (by omega) (by omega)
  choose z hz hq using fun i : Fin (c+1) => each i.val (by omega)
  have hc : (univ : Finset (Fin (c+1))).card ≤ (candidates R Q s t).card := by
    apply card_le_card_of_injOn z
    · intro i _
      exact mem_filter.mpr ⟨mem_univ _,a,p,a-i.val,i.val,hz i,hq i,by omega⟩
    · intro i _ j _ he
      have h₁ := p.2 ((hz i).join (show Path R (z i) t (j.val+1) by rw [he]; exact (hq j).mono sub))
      have h₂ := p.2 ((hz j).join (show Path R (z j) t (i.val+1) by rw [← he]; exact (hq i).mono sub))
      omega
  simpa using hc
end VeryFaulty.Source
