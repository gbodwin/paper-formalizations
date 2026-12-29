import VeryFaulty.Probability

namespace VeryFaulty.Source.Tie
variable {V : Type} {R Q P : Rel V} {s t x y u : V} {a b : ℕ}

def both (R Q : Rel V) : Rel V := fun x y => R x y ∧ Q x y
def Single (R : Rel V) := ∀ ⦃x y z⦄, R x y → R x z → y = z
def Inside (Q R : Rel V) (s : V) :=
  ∀ ⦃x y d⦄, Path Q s x d → Q x y → R x y

/-- A prescription is fixed before the graph and random tape are considered.
The last law only compares alternatives reachable from the start. -/
structure Rule (V : Type) where
  pick : Rel V → V → Rel V
  sub : ∀ ⦃R t x y⦄, pick R t x y → R x y
  single : ∀ R t, Single (pick R t)
  realize : ∀ ⦃R s t d⦄, Best R s t d → Path (pick R t) s t d
  initial : ∀ ⦃R s u t a b⦄, Best R s t (a+b) → Path (pick R t) s u a →
    Path (pick R t) u t b → Path (both (pick R t) (pick R u)) s u a
  persist : ∀ ⦃R Q s t d⦄, Best R s t d → Path (both (pick R t) Q) s t d →
    Inside Q R s → Path (both (pick R t) (pick Q t)) s t d

theorem inside_path (h : Inside Q R s) (p : Path Q s x a) : Path R s x a := by
  induction p with
  | nil => exact .nil _
  | step e _ ih => exact .step (h (.nil _) e) (ih (fun _ _ _ q => h (.step e q)))

theorem synchronize (h : Single P) (hr : ∀ ⦃x y⦄, R x y → P x y)
    (hq : ∀ ⦃x y⦄, Q x y → P x y)
    (p : Path R s x a) (q : Path Q s y a) : x = y ∧ Path (both R Q) s x a := by
  induction p with
  | nil => cases q; exact ⟨rfl,.nil _⟩
  | step e _ ih =>
    cases q with
    | step f z =>
      obtain rfl := h (hr e) (hq f)
      exact ⟨(ih z).1,.step ⟨e,f⟩ (ih z).2⟩

theorem last_transfer {J : Finset V} (h : Single R) (p : Path (both R Q) s t (a+1))
    (l : Last R s t J a) : Last Q s t J a := by
  obtain ⟨v,hv,z,f⟩ := l
  induction a generalizing s with
  | zero =>
    cases z
    cases p with
    | step e q => cases q; exact ⟨v,hv,.nil _,e.2⟩
  | succ a ih =>
    cases z with
    | step e q =>
      cases p with
      | step m u =>
        obtain rfl := h e m.1
        obtain ⟨w,hw,r,g⟩ := ih u q
        exact ⟨w,hw,.step m.2 r,g⟩

/-- Fixed lexicographic order of next vertices on shortest paths. -/
def Lex (ρ : V ↪ ℕ) (R : Rel V) (t : V) : Rel V :=
  fun x y => R x y ∧ ∃ a, Best R x t (a+1) ∧ Path R y t a ∧
    ∀ z, R x z → Path R z t a → ρ y ≤ ρ z

variable (ρ : V ↪ ℕ)

theorem rank (e : Lex ρ R t x y) (p : Best R x t (a+1)) :
    ∀ z, R x z → Path R z t a → ρ y ≤ ρ z := by
  obtain ⟨_,b,q,_,h⟩ := e
  have := p.2 q.1
  have := q.2 p.1
  rwa [show a = b by omega]

theorem unique (R : Rel V) (t : V) : Single (Lex ρ R t) := by
  rintro x y z ⟨e,a,p,q,h⟩ ⟨f,b,r,w,k⟩
  have := p.2 r.1; have := r.2 p.1
  obtain rfl : a = b := by omega
  exact ρ.injective (le_antisymm (h _ f w) (k _ e q))

theorem realize (p : Best R s t a) : Path (Lex ρ R t) s t a := by
  classical
  induction a generalizing s with
  | zero => cases p.1; exact .nil _
  | succ a ih =>
    let C := fun n => ∃ y, R s y ∧ Path R y t a ∧ ρ y = n
    obtain ⟨_,y,e,q⟩ := best_tail p
    have ex : ∃ n, C n := ⟨_,_,e,q.1,rfl⟩
    obtain ⟨m,f,w,h⟩ := Nat.find_spec ex
    refine .step ⟨f,a,p,w,fun z g u => h.symm ▸ Nat.find_min' ex ⟨z,g,u,rfl⟩⟩
      (ih ⟨w,fun _ r => Nat.le_of_succ_le_succ (p.2 (.step f r))⟩)

theorem initial (p : Best R s t (a+b)) (q : Path (Lex ρ R t) s u a)
    (w : Path (Lex ρ R t) u t b) :
    Path (both (Lex ρ R t) (Lex ρ R u)) s u a := by
  induction q with
  | nil => exact .nil _
  | @step x y u d e r ih =>
    rw [Nat.succ_add] at p
    have tail := w.mono (Q := R) (fun _ _ h => h.1)
    have small : Best R x u (d+1) :=
      ⟨.step e.1 (r.mono (fun _ _ h => h.1)),fun _ h => by have := p.2 (h.join tail); omega⟩
    exact .step ⟨e,e.1,d,small,r.mono (fun _ _ h => h.1),
      fun z f j => rank ρ e p z f (j.join tail)⟩
        (ih ⟨(r.mono (fun _ _ h => h.1)).join tail,fun _ h =>
          Nat.le_of_succ_le_succ (p.2 (.step e.1 h))⟩ w)

theorem persist (p : Best R s t a) (q : Path (both (Lex ρ R t) Q) s t a)
    (h : Inside Q R s) : Path (both (Lex ρ R t) (Lex ρ Q t)) s t a := by
  induction a generalizing s with
  | zero => cases q; exact .nil _
  | succ a ih =>
    have best : Best Q s t (a+1) :=
      ⟨q.mono (fun _ _ e => e.2),fun _ r => p.2 (inside_path h r)⟩
    cases q with
    | @step x y _ _ e r =>
      refine .step ⟨e.1,e.2,a,best,r.mono (fun _ _ f => f.2),?_⟩
        (ih ⟨r.mono (fun _ _ f => f.1.1),fun _ z => Nat.le_of_succ_le_succ (p.2 (.step e.1.1 z))⟩
          r (fun _ _ _ u => h (.step e.2 u)))
      exact fun z f u => rank ρ e.1 p z (h (.nil _) f)
        (inside_path (fun _ _ _ v => h (.step f v)) u)

def lex : Rule V where
  pick := Lex ρ
  sub := fun _ _ _ _ h => h.1
  single := unique ρ
  realize := fun _ _ _ _ => realize ρ
  initial := fun _ _ _ _ _ _ => initial ρ
  persist := fun _ _ _ _ _ => persist ρ

noncomputable def ordered [Fintype V] : Rule V :=
  lex ⟨fun x => (Fintype.equivFin V x).val,fun _ _ h => (Fintype.equivFin V).injective (Fin.ext h)⟩
end VeryFaulty.Source.Tie
