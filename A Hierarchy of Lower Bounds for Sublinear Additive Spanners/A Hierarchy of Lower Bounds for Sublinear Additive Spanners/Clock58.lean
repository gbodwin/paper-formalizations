import Finish56
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


variable {E : V → V → Prop} {x y u v : V} {m n j : ℕ}

def Trace (E : V → V → Prop) (x y : V) (d j : ℕ) (u : V) :=
  j≤d ∧ Walk E x u j ∧ Walk E u y (d-j)
def Live (E : V → V → Prop) (x y : V) (d : ℕ) (u : V) :=
  ∃ j, Trace E x y d j u
def Rigid (E : V → V → Prop) (x y : V) (d : ℕ) : Prop :=
  ∀ j u v, Trace E x y d j u → Trace E x y d j v → u=v

theorem traceOf (w : Walk E x u m) (z : Walk E u y n) (s : m+n=d) : Trace E x y d m u :=
  ⟨by omega,w,by rwa [show d-m=n by omega]⟩

theorem splitLast (w : Walk E x u n) :
    (x=u ∧ n=0) ∨ ∃ y m, Walk E x y m ∧ E y u ∧ n=m+1 := by
  induction w with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | step e => exact Or.inr ⟨_,_,.nil _,e,rfl⟩
  | join p _ a b =>
    rcases b with ⟨rfl,rfl⟩|⟨z,m,h,e,rfl⟩
    · exact a
    exact Or.inr ⟨_,_,p.join h,e,by omega⟩

theorem surround (s : ∀ a b, E a b → E b a)
    (floor : ∀ n, Walk E x y n → d≤n) (w : Live E x y d u) (i : x≠u) (k : y≠u) :
    ∃ a b, a≠b ∧ E u a ∧ E u b ∧ Live E x y d a ∧ Live E x y d b := by
  obtain ⟨j,p,l,r⟩ := w
  obtain ⟨a,m,h,e,q⟩ := (splitLast l).resolve_left (fun f => i f.1)
  obtain ⟨b,n,g,f,t⟩ := (splitLast (r.rev.mono fun a b z => s b a z)).resolve_left (fun z => k z.1)
  have c : Walk E b y n := g.rev.mono (fun a b z => s b a z)
  refine ⟨a,b,?_,s _ _ e,s _ _ f,⟨_,traceOf h ((Walk.step e).join r) (by omega)⟩,
    ⟨_,traceOf (l.join (.step (s _ _ f))) c (by omega)⟩⟩
  rintro rfl
  have := floor _ (h.join c)
  omega

theorem timed (w : Trace E x y d j u) (f : V → ℕ) (a : f x=0) (b : f y=d)
    (lip : ∀ i k, E i k → Live E x y d i → Live E x y d k → near (f i) (f k)) : f u=j := by
  have p {v w : V} {m n t : ℕ} (z : Walk E v w n) (r : Walk E x v m) (s : Walk E w y t)
      (q : m+n+t=d) : f w ≤ f v+n := by
    induction z generalizing m t with
    | nil => omega
    | step e =>
      exact (lip _ _ e ⟨_,traceOf r ((Walk.step e).join s) (by omega)⟩
        ⟨_,traceOf (r.join (.step e)) s q⟩).2
    | join h k i l =>
      have := i r (k.join s) (by omega)
      have := l (r.join h) s (by omega)
      omega
  obtain ⟨s,h,g⟩ := w
  have := p h (.nil _) g (by omega)
  have := p g h (.nil _) (by omega)
  omega

def Dial (E : V → V → Prop) (x y : V) (d : ℕ) (R : V → ℕ) :=
  R x=0 ∧ R y=d ∧ (∀ z, R z≤d) ∧ ∀ a b, E a b → near (R a) (R b)

theorem far (sym : ∀ a b, E a b → E b a) (h : ∀ n, Walk E x y n → d≤n) :
    ∃ R, Dial E x y d R ∧ ∀ z, R z<d → Walk E x z (R z) := by
  have p (z : V) : ∃ n, n=d ∨ Walk E x z n := ⟨_,Or.inl rfl⟩
  let f (z : V) := Nat.find (p z)
  have a (z : V) : f z ≤ d := Nat.find_min' (p z) (Or.inl rfl)
  have b (u v : V) (e : E u v) : f v ≤ f u + 1 := by
    rcases Nat.find_spec (p u) with eq|w
    · change f u=d at eq
      exact (a v).trans (by omega)
    exact Nat.find_min' (p v) (Or.inr (.join w (.step e)))
  have c : f x≤0 := Nat.find_min' (p x) (Or.inr (.nil x))
  have m : d≤f y := (Nat.find_spec (p y)).elim (fun z => z.ge) (h _)
  exact ⟨f,⟨by omega,le_antisymm (a y) m,a,fun i j e => ⟨b _ _ (sym _ _ e),b _ _ e⟩⟩,
    fun z k => (Nat.find_spec (p z)).resolve_left k.ne⟩

theorem determined (sym : ∀ a b, E a b → E b a) (h : ∀ n, Walk E x y n → d≤n)
    (walk : Walk E x y d) (p : 0<d) (w : ∀ R, Dial E x y d R → R u=j) : Trace E x y d j u := by
  obtain ⟨R,f,r⟩ := far sym h
  obtain ⟨S,g,s⟩ := far sym (x:=y) (y:=x) (fun _ z => h _ (z.rev.mono (fun a b t => sym b a t)))
  have m := w R f
  have n := w (fun v => d-S v) ⟨by simp [g.2.1],by simp [g.1],fun _ => Nat.sub_le _ _,by
    intro a b e
    have k := g.2.2.2 _ _ e
    unfold near at *;dsimp;omega⟩
  have b := g.2.2.1 u
  have c : R u+S u=d := by omega
  by_cases a : R u=d
  · have e := s u (by omega)
    rw [show S u=0 by omega] at e
    obtain ⟨rfl,_⟩ := (splitLast e).resolve_right (by rintro ⟨_,_,_,_,l⟩;omega)
    rw [show j=d by omega]
    exact traceOf walk (.nil _) rfl
  by_cases z : S u=d
  · have e := r u (by omega)
    rw [show R u=0 by omega] at e
    obtain ⟨rfl,_⟩ := (splitLast e).resolve_right (by rintro ⟨_,_,_,_,l⟩;omega)
    rw [show j=0 by omega]
    exact traceOf (.nil _) walk (by omega)
  rw [← m]
  exact traceOf (r u (by omega)) ((s u (by omega)).rev.mono fun a b t => sym b a t) c

end Tower
end
