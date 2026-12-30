import DPCharge
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}

/-- Elementary properties of the price scale. Real addition uses 1 as the unit
and half the open interval length as the increment. -/
structure DenseScale (s : Scale R) : Prop where
  comm : ∀ a b, s.add a b = s.add b a
  unit : ∃ u, ¬s.le u s.zero
  room : ∀ a b, ¬s.le b a → ∃ r, ¬s.le r s.zero ∧ ¬s.le b (s.add a r)

variable {s : Scale R} {f : V × V → R}

def shift (s : Scale R) (f : V × V → R) (r : R) :=
  fun e => s.add (f e) r

theorem smallPair (u : DenseScale s) {a b : R} (h : ¬s.le b a)
    {l : List (V × V)} (eq : cost s f l = a) :
    ∃ r, ¬s.le r s.zero ∧ ∀ q, s.le q r → ¬s.le b (cost s (shift s f q) l) := by
  subst a
  induction l generalizing b with
  | nil =>
    obtain ⟨v,i⟩ := u.unit
    exact ⟨v,i,fun _ _ => h⟩
  | cons e l ih =>
    obtain ⟨r,i,j⟩ := u.room _ _ h
    change ¬s.le b (s.add (s.add (f e) (cost s f l)) r) at j
    rw [s.assoc] at j
    -- A second interval is needed to reserve space for the head edge.
    obtain ⟨w,g,k⟩ := u.room (cost s f l) (s.add (cost s f l) r)
      (by rw [u.comm];exact fun bad => i ((s.postAdd (cost s f l) _ s.zero).mp
        (by rw [s.left]; exact bad)))
    obtain ⟨z,m,n⟩ := u.room _ _ k
    obtain ⟨d,c,a⟩ := ih (b:=s.add (cost s f l) w) (by
      rw [u.comm];exact fun bad => g ((s.postAdd (cost s f l) _ s.zero).mp
        (by rw [s.left]; exact bad)))
    have pick : ∃ y, ¬s.le y s.zero ∧ s.le y z ∧ s.le y d := by
      rcases s.total z d with e|e
      · exact ⟨z,m,s.refl _,e⟩
      exact ⟨d,c,e,s.refl _⟩
    obtain ⟨y,fresh,jz,jd⟩ := pick
    refine ⟨y,fresh,fun q le bad => ?_⟩
    apply j
    apply s.trans bad
    change s.le (s.add (s.add (f e) q) (cost s (shift s f q) l)) _
    rw [s.assoc,u.comm q]
    apply (s.preAdd _ _ _).mpr
    have lo := (s.total _ _).resolve_right (a q (s.trans le jd))
    exact s.trans (s.trans ((s.postAdd q _ _).mpr lo)
      ((s.preAdd _ _ _).mpr (s.trans le jz))) ((s.total _ _).resolve_right n)

end Bridge.Clean.Distance
