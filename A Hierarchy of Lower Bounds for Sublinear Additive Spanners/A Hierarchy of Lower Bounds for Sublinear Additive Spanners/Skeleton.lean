import Actual56
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

structure Query (F J : Alphabet l) where
  x : Site F J
  a : Label F
  b : Label J

variable (q : Query F J)

def site (i : ℕ) : Site F J :=
  (atTime F q.x.1 q.a ((i+1)/2),atTime J q.x.2 q.b (i/2))
def atNode (i : ℕ) (x : Site F J) : Node := ⟨i,x.1.val,x.2.val⟩
def reached (i : ℕ) (x : Site F J) :=
  Projection F J (atNode F J 0 (site F J q 0)) (atNode F J i x)

def goes (i : ℕ) (x y : Site F J) (c : V) :=
  if i%2=0 then ∃ a, c=P.left a ∧ y=(plus F x.1 a,x.2)
  else ∃ b, c=P.right b ∧ y=(x.1,plus J x.2 b)

def target (i : ℕ) := if i%2=0 then P.left q.a else P.right q.b

theorem site0 : site F J q 0=q.x := by simp [site,Unequal.zero]
theorem siteEnd : site F J q (2*l)=finish F J q.x q.a q.b l := by
  simp [site,finish,show (2*l+1)/2=l by omega,show 2*l/2=l by omega]

theorem advance (i : ℕ) : goes F J P i (site F J q i) (site F J q (i+1)) (target F J P q i) := by
  unfold goes target site
  split
  · rename_i k
    exact ⟨q.a,rfl,by rw [show (i+1+1)/2=(i+1)/2+1 by omega,
      show (i+1)/2=i/2 by omega,Unequal.advance]⟩
  rename_i k
  exact ⟨q.b,rfl,by rw [show (i+1+1)/2=(i+1)/2 by omega,show (i+1)/2=i/2+1 by omega,
    Unequal.advance J]⟩

variable {i j : ℕ} {x y : Site F J} {c : V}

theorem step (g : goes F J P i x y c) :
    Projection F J (atNode F J i x) (atNode F J (i+1) y) := by
  apply Modular21.forward
  refine ⟨rfl,?_⟩
  unfold goes at g
  by_cases h : i%2=0
  · rw [ite_eq_left h] at g
    rw [ite_eq_left (show (atNode F J i x).row%2=0 from h)]
    obtain ⟨a,_,rfl⟩ := g
    exact ⟨⟨_,a.property,rfl⟩,rfl⟩
  rw [ite_eq_right h] at g
  rw [ite_eq_right (show ¬(atNode F J i x).row%2=0 from h)]
  obtain ⟨b,_,rfl⟩ := g
  exact ⟨⟨_,b.property,rfl⟩,rfl⟩

theorem directed (h : i≤j) :
    Projection F J (atNode F J i (site F J q i)) (atNode F J j (site F J q j)) := by
  induction j,h using Nat.le_induction with
  | base => exact reflexive _ _ _
  | succ j _ ih =>
    exact Modular21.trans F J ih (Modular21.forward F J
      (canonical F J q.a.property q.b.property j))

theorem letter {a b : Label F} {x : Fin F.modulus} (hl : 2≤l)
    (e : plus F x a = plus F x b) : a=b := by
  have s : x.val+a.val.val ≡ x.val+b.val.val [MOD F.modulus] := congrArg Fin.val e
  have u := F.bound _ a.property
  have v := F.bound _ b.property
  exact Subtype.ext (Fin.ext (Alphabet.noWrap (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) s)
    (F.positive _ a.property) (F.positive _ b.property)
    ((Nat.le_mul_of_pos_left _ (by omega)).trans u)
    ((Nat.le_mul_of_pos_left _ (by omega)).trans v)))

theorem force (hl : 2≤l) (hi : i<2*l) (g : goes F J P i x y c)
    (s : reached F J q i x) (w : y=site F J q (i+1)) :
    x=site F J q i ∧ c=target F J P q i := by
  subst y
  have t := Modular21.trans F J (step F J P g) (directed F J q hi)
  have a : x=site F J q i := by
    have z := (Modular21.unique F J (by omega) q.a.property q.b.property
      q.x.1.isLt q.x.2.isLt (u:=atNode F J i x) x.1.isLt x.2.isLt s t).2
    exact Prod.ext (Fin.ext (congrArg Node.left z)) (Fin.ext (congrArg Node.right z))
  subst x
  have r := advance F J P q i
  refine ⟨rfl,?_⟩
  unfold goes at g r
  split at g <;> rename_i e
  · rw [ite_eq_left e] at r
    obtain ⟨a,h,z⟩ := g
    obtain ⟨b,j,k⟩ := r
    rw [h,j,letter F hl (Prod.mk.inj (z.symm.trans k)).1]
  rw [ite_eq_right e] at r
  obtain ⟨a,h,z⟩ := g
  obtain ⟨b,j,k⟩ := r
  rw [h,j,letter J hl (Prod.mk.inj (z.symm.trans k)).2]
end Tower
end
