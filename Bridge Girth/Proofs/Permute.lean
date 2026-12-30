import TripleSlots
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest
open Dye
variable {P : Type} {A : P → P → Prop}

def triple (l : List P) (f : P → P → P → Nat) :=
  total l (fun x => total l (fun y => total l (f x y)))

theorem swap23 (l : List P) (f : P → P → P → Nat) :
    triple l (fun x y z => f x z y) = triple l f := by
  exact Dye.eq (fun x _ => (swap l l (f x)).symm)

theorem swap12 (l : List P) (f : P → P → P → Nat) :
    triple l (fun x y z => f y x z) = triple l f :=
  (swap l l (fun x y => total l (f x y))).symm

theorem triangleSum (l : List P) (f : P → P → P → Nat) :
    triple l (fun x y z => f x y z + f y x z + f x z y +
      f y z x + f z x y + f z y x) = 6*triple l f := by
  have a : triple l (fun x y z => f y z x) = triple l f :=
    (swap12 l (fun x y z => f x z y)).trans (swap23 l f)
  have b : triple l (fun x y z => f z x y) = triple l f :=
    (swap23 l (fun x y z => f y x z)).trans (swap12 l f)
  have c : triple l (fun x y z => f z y x) = triple l f :=
    (swap23 l (fun x y z => f y z x)).trans a
  have e := swap12 l f
  have g := swap23 l f
  change _ = 6*triple l f
  have split : triple l (fun x y z => f x y z + f y x z + f x z y + f y z x + f z x y + f z y x) =
      triple l f + triple l (fun x y z => f y x z) + triple l (fun x y z => f x z y) +
      triple l (fun x y z => f y z x) + triple l (fun x y z => f z x y) + triple l (fun x y z => f z y x) := by
    simp only [triple,Dye.add]
  rw [split,e,g,a,b,c]; omega

theorem orderThree (o : Strict A) (x y z : P) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (A x y ∧ A y z) ∨ (A y x ∧ A x z) ∨ (A x z ∧ A z y) ∨
    (A y z ∧ A z x) ∨ (A z x ∧ A x y) ∨ (A z y ∧ A y x) := by
  rcases o.total _ _ xy with a|a <;> rcases o.total _ _ xz with b|b <;>
    rcases o.total _ _ yz with c|c <;> first
      | exact .inl ⟨a,c⟩
      | exact .inr (.inl ⟨a,b⟩)
      | exact .inr (.inr (.inl ⟨b,c⟩))
      | exact .inr (.inr (.inr (.inl ⟨c,b⟩)))
      | exact .inr (.inr (.inr (.inr (.inl ⟨b,a⟩))))
      | exact .inr (.inr (.inr (.inr (.inr ⟨c,a⟩))))

theorem countThree (o : Strict A) (l : List P) (nd : l.Nodup) (f : P → P → P → Nat)
    (pay : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, A x y → A y z → 1 ≤ f x y z) :
    l.length*(l.length*l.length) ≤ 3*(l.length*l.length) + 6*triple l f := by
  let g := fun x y z => f x y z + f y x z + f x z y + f y z x + f z x y + f z y x
  let d := fun x y _z : P => flag (x=y)
  have bound : triple l (fun _ _ _ => 1) ≤ triple l (fun x y z =>
      d x y z + d x z y + d y z x + g x y z) := by
    apply mon; intro x m; apply mon; intro y n; apply mon; intro z r
    change 1 ≤ _
    dsimp only
    unfold d g
    by_cases xy : x=y
    · simp only [flag,ite_eq_left xy]; omega
    by_cases xz : x=z
    · simp only [flag,ite_eq_left xz]; omega
    by_cases yz : y=z
    · simp only [flag,ite_eq_left yz]; omega
    rcases orderThree o _ _ _ xy xz yz with a|a|a|a|a|a
    · have := pay _ m _ n _ r a.1 a.2; omega
    · have := pay _ n _ m _ r a.1 a.2; omega
    · have := pay _ m _ r _ n a.1 a.2; omega
    · have := pay _ n _ r _ m a.1 a.2; omega
    · have := pay _ r _ m _ n a.1 a.2; omega
    have := pay _ r _ n _ m a.1 a.2; omega
  have diag : triple l d = l.length*l.length := by
    unfold triple d
    simp only [Dye.const,scale]
    have one : ∀ x ∈ l, total l (fun y => flag (x=y)) = 1 := by
      intro x m; simpa only [Nat.mul_one,eq_comm] using onlyOne m nd (fun _ => 1)
    rw [Dye.eq one,Dye.const,Nat.mul_one]
  have e := (swap23 l d).trans diag
  have a := (swap12 l (fun x y z => d x z y)).trans e
  have b : triple l g = 6*triple l f := triangleSum l f
  unfold triple at *
  simp only [Dye.const,Nat.mul_one,Dye.add] at *
  omega
end Bridge.Clean.Time.Nest
