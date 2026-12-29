import VeryFaulty.Unit
namespace VeryFaulty.Source
open Finset

variable {V : Type}
abbrev Rel (V : Type) := V → V → Prop
inductive Path (R : Rel V) : V → V → ℕ → Prop
  | nil (x) : Path R x x 0
  | step {x y t d} : R x y → Path R y t d → Path R x t (d+1)
variable {R Q : Rel V} {s t x y : V} {a b d : ℕ}

theorem Path.join (p : Path R s x a) (q : Path R x t b) : Path R s t (a+b) := by
  induction p with
  | nil => simpa
  | step h _ ih => rw [Nat.succ_add]; exact .step h (ih q)

theorem Path.mono (p : Path R s t a) (h : ∀ ⦃x y⦄, R x y → Q x y) : Path Q s t a := by
  induction p with
  | nil => exact .nil _
  | step e _ ih => exact .step (h e) ih

theorem Path.append (p : Path R s x a) (h : R x t) : Path R s t (a+1) := p.join (.step h (.nil _))

theorem Path.rev (p : Path R s t a) (h : ∀ ⦃x y⦄, R x y → R y x) : Path R t s a := by
  induction p with
  | nil => exact .nil _
  | step e _ ih => exact ih.append (h e)

def Best (R : Rel V) (s t : V) (a : ℕ) :=
  Path R s t a ∧ ∀ ⦃b⦄, Path R s t b → a ≤ b

theorem shortest (p : Path R s t a) : ∃ d ≤ a, Best R s t d := by
  classical
  have ex : ∃ d, Path R s t d := ⟨a,p⟩
  exact ⟨_,Nat.find_min' ex p,Nat.find_spec ex,fun _ q => Nat.find_min' ex q⟩

theorem best_tail (p : Best R s t (a+1)) :
    s ≠ t ∧ ∃ y, R s y ∧ Best R y t a := by
  have hn : s ≠ t := by
    rintro rfl
    have := p.2 (.nil _); omega
  cases p.1 with
  | step e q => exact ⟨hn,_,e,q,fun _ r => Nat.le_of_succ_le_succ (p.2 (.step e r))⟩

theorem Best.split (p : Best R s t d) (r : Path R s x a) (q : Path R x t b) (eq : d = a+b) :
    Best R x t b :=
  ⟨q,fun _ v => Nat.le_of_add_le_add_left (eq ▸ p.2 (r.join v))⟩

variable [DecidableEq V]

noncomputable def Near (R : Rel V) (t : V) (L : ℕ) (T : Finset V) := by
  classical
  exact T.filter fun x => ∃ d ≤ L, Path R x t d

/-- The support of one shortest path, excluding the terminal.
Its final edge and all near vertices can be read from this set. -/
def Spine (R : Rel V) (s t : V) (T : Finset V) : Prop :=
  t ∉ T ∧ (∀ d, Path R s t (d+1) → s ≠ t → s ∈ T) ∧
  (∀ L, (Near R t L T).card ≤ L) ∧
  ∀ Q : Rel V, (∀ ⦃x y⦄, x ∈ T → y ∈ insert t T → R x y → Q x y) →
    ∀ d, Path R s t d → ∃ b ≤ d, Path Q s t b ∧
      (b = 0 ∨ ∃ z ∈ T, Path Q s z (b-1) ∧ Q z t ∧ R z t)

theorem spine_aux (p : Best R s t a) :
    ∃ T : Finset V, t ∉ T ∧ (s ≠ t → s ∈ T) ∧
      (∀ L, (Near R t L T).card ≤ min a L) ∧
      ∀ Q : Rel V, (∀ ⦃x y⦄, x ∈ T → y ∈ insert t T → R x y → Q x y) →
        Path Q s t a ∧ (a = 0 ∨ ∃ z ∈ T, Path Q s z (a-1) ∧ Q z t ∧ R z t) := by
  classical
  induction a generalizing s with
  | zero =>
    cases p.1
    exact ⟨∅,by simp,by simp,by simp [Near],fun _ _ => ⟨.nil _,Or.inl rfl⟩⟩
  | succ a ih =>
    obtain ⟨hn,y,he,q⟩ := best_tail p
    obtain ⟨U,ht,hy,hL,hq⟩ := ih q
    refine ⟨insert s U,by simp [ht,Ne.symm hn],fun _ => mem_insert_self _ _,?_,?_⟩
    · intro L
      by_cases h : a+1 ≤ L
      · have sub : Near R t L (insert s U) ⊆ insert s (Near R t L U) := by
          intro x hx
          obtain ⟨h1,h2⟩ := mem_filter.mp hx
          rcases mem_insert.mp h1 with rfl|hu
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_filter.mpr ⟨hu,h2⟩)
        exact (card_le_card sub).trans ((card_insert_le _ _).trans (by have := hL L; omega))
      · have sub : Near R t L (insert s U) ⊆ Near R t L U := by
          intro x hx
          obtain ⟨h1,b,h2,r⟩ := mem_filter.mp hx
          rcases mem_insert.mp h1 with rfl|hu
          · have := p.2 r; omega
          · exact mem_filter.mpr ⟨hu,b,h2,r⟩
        exact (card_le_card sub).trans ((hL L).trans (by omega))
    intro Q incl
    have ey : y ∈ insert t U := mem_insert.mpr (or_iff_not_imp_left.mpr hy)
    have ey' : Q s y := incl (mem_insert_self _ _) (insert_subset_insert _ (subset_insert _ _) ey) he
    obtain ⟨r,hr⟩ := hq Q (fun _ _ hx hz h => incl (mem_insert_of_mem hx)
      (insert_subset_insert _ (subset_insert _ _) hz) h)
    refine ⟨.step ey' r,.inr ?_⟩
    rcases hr with h0|⟨z,hz,rz,ht',ht''⟩
    · subst a
      cases r
      exact ⟨_,mem_insert_self _ _,.nil _,ey',he⟩
    · have ha : 0 < a := by
        by_contra! h
        have h0 : a = 0 := by omega
        subst a
        cases r
        cases rz
        exact ht hz
      refine ⟨z,mem_insert_of_mem hz,?_,ht',ht''⟩
      simpa [Nat.sub_add_cancel ha] using Path.step ey' rz

theorem spine (R : Rel V) (s t : V) : ∃ T, Spine R s t T := by
  by_cases h : ∃ d, Path R s t d
  · obtain ⟨_,r⟩ := h
    obtain ⟨a,_,p⟩ := shortest r
    obtain ⟨T,ht,hs,hL,hq⟩ := spine_aux p
    exact ⟨T,ht,fun _ _ hn => hs hn,fun L => (hL L).trans (min_le_right _ _),
      fun Q sub _ z => ⟨a,p.2 z,hq Q sub⟩⟩
  · exact ⟨∅,by simp,fun _ p _ => (h ⟨_,p⟩).elim,by simp [Near],fun _ _ _ p => (h ⟨_,p⟩).elim⟩
end VeryFaulty.Source
