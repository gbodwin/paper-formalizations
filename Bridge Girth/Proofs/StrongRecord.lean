import StrongBounds
set_option autoImplicit false
namespace Bridge.Clean.Strong
open Hop Hop.Core Distance Distance.Online
variable {n p T k m h i : Nat} {V P : Type}
  {G B H F : List (V × V)} {x y a b : V} {vs : List V} {w : List (V × V)}

/-- The first new tail works in place of the original demand source. -/
def firstTail (x : V) : List (V × V) → V
| [] => x
| (a,_)::_ => a

theorem bestFromTail (h : BestRoute B H x y w) :
    BestRoute B H (firstTail x w) y w := by
  cases w with
  | nil => exact h
  | cons e w =>
    obtain ⟨p,q⟩ := h
    cases p with
    | go step edge rest =>
      exact ⟨.go (stay _ _) edge rest,fun l t => q _ (t.pre step)⟩

theorem firstTailRecord (book : Book vs i B) (o : Offer vs G F x y)
    (r : Reply F B H x y) (small : Small B H x y) (best : BestRoute B H x y w) :
    Book vs (i+1) H ∧ Clear B (firstTail x w :: w.map Prod.snd) ∧
    H.length=B.length+w.length := by
  have fresh' := bestFromTail best
  have src : firstTail x w ∈ vs := by
    cases w with
    | nil => exact o.start
    | cons e w => exact (o.inside e (r.legal (best.1.fits List.mem_cons_self))).1
  obtain ⟨nd,J,S,d,j,z,t⟩ := book
  have cost := added nd r best small
  have f := fresh'.1.inside (fun e v => o.inside e (r.legal v)) src
  refine ⟨⟨r.nd,_,_,nextData d (clear fresh') f,nextSep d z (clear fresh') j,?_,?_⟩,
    clear fresh',cost⟩
  · rintro q u v (⟨_,c⟩|c)
    · exact fresh'.1.serve r.keep c
    exact (z c).grow r.keep
  simp only [extend,List.length_append,List.length_map,List.length_cons,cost,t]
  omega

variable {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {rank : V → Nat} {t : P}

/-- The ordered incidence cycle of §3.4. Even the simplicity hypothesis
can be dropped here. The final row comes after all the other rows. -/
def Pattern (s : Rows P V) (A : P → P → Prop) (rank : V → Nat)
    (m : Nat) (v : Nat → V) (e : Nat → P) (t : P) :=
  0<m ∧ inc s t (v 0) ∧ inc s t (v m) ∧
    ∀ i, i<m → inc s (e i) (v i) ∧ inc s (e i) (v (i+1)) ∧
      A (e i) t ∧ rank (v i) < rank (v (i+1))

theorem patternFree (d : Data E s ps vs) (safe : Separated E A)
    (up : ∀ ⦃q x y⦄, E q x y → rank x < rank y)
    {v : Nat → V} {e : Nat → P} (bad : Pattern s A rank m v e t) : False := by
  obtain ⟨pos,f,l,step⟩ := bad
  have orient : ∀ q x y, inc s q x → inc s q y → rank x<rank y → E q x y := by
    intro q x y a b lt
    exact (d.sys.total a b (by rintro rfl; omega)).resolve_right
      (fun h => Nat.lt_asymm lt (up h))
  have run : ∀ i, i≤m → Prior E A t (v 0) (v i) ∧ rank (v 0) ≤ rank (v i) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨.same,Nat.le_refl _⟩
    | succ i ih =>
      intro h
      obtain ⟨a,b,o,u⟩ := step i h
      obtain ⟨g,r⟩ := ih (by omega)
      exact ⟨.step g o (orient _ _ _ a b u),Nat.le_trans r (Nat.le_of_lt u)⟩
  have lt := (step (m-1) (by omega)).2.2.2
  rw [show m-1+1=m by omega] at lt
  exact safe (orient _ _ _ f l (Nat.lt_of_le_of_lt (run (m-1) (by omega)).2 lt))
    (run _ (Nat.le_refl _)).1

def PatternBound (n m C : Nat) :=
  ∀ {P V : Type} {E : Edge P V} {s : Rows P V} {ps : List P} {vs : List V}
    {A : P → P → Prop} {rank : V → Nat},
    Data E s ps vs → Strict A → vs.length=n → ps.length=n →
    (∀ ⦃q x y⦄, E q x y → rank x < rank y) →
    (∀ v e t, ¬ Pattern s A rank m v e t) → s.length ≤ C

theorem theorem31Reduction (hn : 0<n) (a : Admits n n T)
    {C : Nat} (ext : PatternBound n m C) : T ≤ 2*C := by
  obtain ⟨_,⟨_,_,_,_,_,_,_,d,o,_,⟨rank,up⟩,g,x,y,rfl⟩,_,b⟩ := corollary47 hn hn a
  have sep := aligned d.sys.orders o (uncap d (y.symm ▸ g)) rank up
  exact Nat.le_trans b (Nat.mul_le_mul_left _
    (ext d o x y (fun {_ _ _} h => up h) (fun _ _ _ h => patternFree d sep up h)))
end Bridge.Clean.Strong
