import Staircase
set_option autoImplicit false
namespace Bridge.Clean.Dye
variable {X Y : Type} {s : List X} {f g : X → Nat}

def total (s : List X) (f : X → Nat) := (s.map f).sum

@[simp] theorem empty (f : X → Nat) : total [] f = 0 := rfl
@[simp] theorem plus (x : X) (s : List X) (f : X → Nat) :
    total (x::s) f = f x + total s f := by simp [total]

theorem eq (h : ∀ x ∈ s, f x = g x) : total s f = total s g :=
  congrArg List.sum (List.map_congr_left h)

theorem mon (h : ∀ x ∈ s, f x ≤ g x) : total s f ≤ total s g := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons x s ih =>
    rw [plus,plus]
    exact Nat.add_le_add (h x (by simp)) (ih (fun a b => h a (by simp [b])))

theorem const (s : List X) (n : Nat) : total s (fun _ => n) = s.length*n := by
  simp [total,List.map_const',List.sum_replicate_nat]

theorem add (s : List X) (f g : X → Nat) :
    total s (fun x => f x + g x) = total s f + total s g := by
  induction s with
  | nil => rfl
  | cons x s ih => rw [plus,ih,plus,plus]; omega

theorem scale (s : List X) (d : Nat) (f : X → Nat) :
    total s (fun x => d*f x) = d*total s f := by
  induction s with
  | nil => simp
  | cons x s ih => rw [plus,ih,plus,Nat.mul_add]

theorem swap (s : List X) (t : List Y) (f : X → Y → Nat) :
    total s (fun x => total t (f x)) = total t (fun y => total s (fun x => f x y)) := by
  induction s with
  | nil => simp [const]
  | cons x s ih => rw [plus,ih]; simp only [plus,add]

noncomputable def flag (A : Prop) : Nat := by
  classical
  exact if A then 1 else 0

theorem flags (s : List X) (A : X → Prop) :
    total s (fun x => flag (A x)) = count s A := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [plus,ih]
    by_cases a : A x <;> simp [flag,count,select,a,Nat.add_comm]

theorem onlyOne {x : X} (h : x ∈ s) (nd : s.Nodup) (g : X → Nat) :
    total s (fun y => flag (y = x)*g y) = g x := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    obtain ⟨n,m⟩ := List.nodup_cons.mp nd
    rw [plus]
    rcases List.mem_cons.mp h with e|e
    · subst a
      have z : total s (fun y => flag (y = x)*g y) = total s (fun _ => 0) :=
        eq (fun y hy => by simp [flag,show y ≠ x from fun a => n (a ▸ hy)])
      rw [z,const]; simp [flag]
    have ne : a ≠ x := by intro a; exact n (a.symm ▸ e)
    rw [ih e m]; simp [flag,ne]

noncomputable def paint (f : X → Nat) (x : X) (i : Nat) (u : X) : Nat := by
  classical
  exact if u=x then i else f u

@[simp] theorem same (f : X → Nat) (x : X) (i : Nat) : paint f x i x = i := by simp [paint]

theorem away (f : X → Nat) {x y : X} (i : Nat) (h : y ≠ x) :
    paint f x i y = f y := by simp [paint,h]

theorem twice (f : X → Nat) (x : X) (i j : Nat) :
    paint (paint f x i) x j = paint f x j := by
  funext u; by_cases e : u=x <;> simp [paint,e]

theorem commute (f : X → Nat) {x y : X} (i j : Nat) (h : x ≠ y) :
    paint (paint f x i) y j = paint (paint f y j) x i := by
  funext u
  by_cases e : u=x
  · subst u; simp [paint,h]
  simp [paint,e]

end Bridge.Clean.Dye
