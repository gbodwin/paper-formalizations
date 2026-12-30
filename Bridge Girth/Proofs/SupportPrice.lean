import Slope
set_option autoImplicit false
namespace Bridge.Clean.Hop.Cone
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}
variable {U : P × V → Int} {B : P × V → Nat} {G : Graph V} {l d : Nat}

def network (E : Edge P V) (U : P × V → Int) : Graph V :=
  fun x y c => ∃ r, NextEdge E r x y ∧ (c:Int) = rise U r x y

theorem interval (D : Data E s ps vs) (w : Wins E ps U)
    (e : E r x y) (bound : ix E s r y ≤ ix E s r x + k) :
    (∃ c m, Trip (network E U) x y c m ∧ (c:Int) = rise U r x y) ∧
    ∀ q ∈ ps, q≠r → rise U q x y < rise U r x y := by
  induction k using Nat.strongRecOn generalizing x y with
  | ind k ih =>
    by_cases split : ∃ z, E r x z ∧ E r z y
    · obtain ⟨z,h,g⟩ := split
      have l := D.rise h
      have t := D.rise g
      obtain ⟨⟨c,i,u,a⟩,s1⟩ := ih (ix E s r z-ix E s r x) (by omega) h (by omega)
      obtain ⟨⟨d,j,v,b⟩,s2⟩ := ih (ix E s r y-ix E s r z) (by omega) g (by omega)
      refine ⟨⟨_,_,append u v,?_⟩,?_⟩
      · unfold rise at a b ⊢; omega
      intro q mq ne
      have h1 := s1 q mq ne
      have h2 := s2 q mq ne
      unfold rise at h1 h2 ⊢; omega
    have next : NextEdge E r x y := ⟨e,split⟩
    have p := (w next).1
    have e' := Int.toNat_of_nonneg (show 0 ≤ rise U r x y by omega)
    exact ⟨⟨_,_,.go ⟨r,next,e'⟩ (.stay y),e'⟩,(w next).2⟩

theorem sole (D : Data E s ps vs) (w : Wins E ps U)
    (e : E r x y) (a : E q x y) : r=q := by
  by_cases ne : r=q
  · exact ne
  have b := (interval D w e (k := ix E s r y) (by omega)).2 q
    (D.row _ (D.sys.support a).1) (Ne.symm ne)
  have c := (interval D w a (k := ix E s q y) (by omega)).2 r
    (D.row _ (D.sys.support e).1) ne
  omega

theorem valid (D : Data E s ps vs) (w : Wins E ps U) : Valid (network E U) vs := by
  constructor
  · rintro x y c ⟨r,e,eq⟩
    obtain ⟨a,b⟩ := D.sys.support e.1
    have := (w e).1
    exact ⟨D.col _ a,D.col _ b,fun h => D.sys.irr (h ▸ e.1),by omega⟩
  rintro x y c d ⟨r,e,eq⟩ ⟨q,g,h⟩
  have := sole D w e.1 g.1; subst q; omega

variable {S : List (V × V)}
def Controlled (E : Edge P V) (s : Rows P V) (S : List (V × V))
    (r : P) (U : P × V → Int) (x y : V) (c m : Nat) :=
  rise U r x y ≤ (c:Int) ∧ (rise U r x y = (c:Int) →
    Tight E s S r x y (ix E s r x) (ix E s r y) m)

theorem accumulate (D : Data E s ps vs)
    (step : ∀ ⦃x y c⦄, G x y c → Controlled E s S r U x y c 1)
    (t : Trip G x y c m) : Controlled E s S r U x y c m := by
  induction t with
  | stay => exact ⟨by simp [rise],fun _ => .inl ⟨rfl,rfl⟩⟩
  | @go x z y a b m e _ ih =>
    obtain ⟨le,h⟩ := step e
    obtain ⟨le',g⟩ := ih
    unfold rise at le le'
    refine ⟨by unfold rise; omega,fun eq => ?_⟩
    unfold rise at eq h g
    rw [Nat.add_comm m 1]
    exact compose D (h (by omega)) (g (by omega))

theorem control (D : Data E s ps vs) (w : Wins E ps U)
    (mr : r ∈ ps) (e : network E U x y c) : Controlled E s S r U x y c 1 := by
  obtain ⟨q,h,eq⟩ := e
  by_cases same : r=q
  · subst q
    exact ⟨Int.le_of_eq eq.symm,fun _ => .inr ⟨h.1,rfl,rfl,.inl (Nat.le_of_eq (unit D h))⟩⟩
  have := (w h).2 r mr same
  exact ⟨by omega,by omega⟩

theorem jumpControl (D : Data E s ps vs) (w : Wins E ps U)
    (mr : r ∈ ps) (e : boost (network E U) S x y c) :
    Controlled E s S r U x y c 1 := by
  rcases e with h|⟨m,_,g⟩
  · exact control D w mr h
  obtain ⟨le,b⟩ := accumulate (S := S) D (fun _ _ _ => control D w mr) g
  refine ⟨le,fun eq => ?_⟩
  rcases b eq with a|⟨h,_⟩
  · exact .inl a
  exact .inr ⟨h,rfl,rfl,.inr ⟨x,⟨y,m,h⟩,Nat.le_refl _,D.rise h⟩⟩

end Bridge.Clean.Hop.Cone
