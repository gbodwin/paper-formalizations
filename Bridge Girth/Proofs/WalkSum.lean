import Moment
set_option autoImplicit false
namespace Bridge.Clean.Time.Trace
open Dye
variable {X Y P : Type} {s : List X}

theorem scaleR (s : List X) (f : X → Nat) (c : Nat) :
    total s (fun x => f x*c) = total s f*c := by
  simp only [Nat.mul_comm _ c,scale]

theorem zeroSum {g : X → Nat} (h : ∀ x ∈ s, g x = 0) : total s g = 0 := by
  rw [Dye.eq (g := fun _ => 0) h,Dye.const,Nat.mul_zero]

theorem lower {g : X → Nat} {x : X} (m : x ∈ s) : g x ≤ total s g := by
  induction s with
  | nil => simp at m
  | cons a l ih =>
    rw [plus]
    rcases List.mem_cons.mp m with rfl|e
    · omega
    have := ih e; omega

theorem term {g : X → Nat} (h : 0 < total s g) : ∃ x ∈ s, 0 < g x := by
  apply Classical.byContradiction
  intro no
  have z := zeroSum (s := s) (g := g) (fun x a => Nat.eq_zero_of_not_pos (fun e => no ⟨x,a,e⟩))
  omega

theorem flatten (l : List X) (f : X → Y) (u : List Y) (nd : u.Nodup)
    (inside : ∀ x ∈ l, f x ∈ u) (g : Y → Nat) :
    total l (fun x => g (f x)) = total u (fun y => mass l f y * g y) := by
  calc
    _ = total l (fun x => total u (fun y => flag (f x=y)*g y)) := by
      apply Dye.eq; intro x m
      simpa only [eq_comm] using (onlyOne (inside x m) nd g).symm
    _ = _ := by
      rw [swap]; apply Dye.eq; intro y _
      rw [scaleR,flags]; rfl

theorem twice_prod (a b : Nat) : 2*(a*b) ≤ a*a + b*b := by
  have go : ∀ x y : Nat, x ≤ y → 2*(x*y) ≤ x*x+y*y := by
    intro x y h
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_mul,Nat.mul_add z,Nat.mul_comm z x,Nat.mul_add]
    omega
  rcases Nat.le_total a b with h|h
  · exact go a b h
  rw [Nat.mul_comm a b,Nat.add_comm]
  exact go b a h

theorem sqSum (l : List X) (g : X → Nat) :
    total l g*total l g ≤ l.length * total l (fun x => g x*g x) := by
  have h := mon (s := l) (f := fun x => total l (fun y => 2*(g x*g y)))
    (g := fun x => total l (fun y => g x*g x + g y*g y))
    (fun _ _ => mon fun _ _ => twice_prod _ _)
  simp only [scale,scaleR,add,Dye.const] at h
  have z : total l (fun x => g x * (l.length*g x)) = l.length * total l (fun x => g x*g x) := by
    rw [← scale]; apply Dye.eq; intro x _; ac_rfl
  rw [z] at h
  omega

abbrev Mat (X : Type) := X → X → Nat
def mul (s : List X) (a b : Mat X) : Mat X := fun x y => total s (fun z => a x z * b z y)

theorem assoc (l : List X) (a b c : Mat X) : mul l (mul l a b) c = mul l a (mul l b c) := by
  funext x y
  unfold mul
  simp only [← scale,← scaleR,Nat.mul_assoc]
  rw [swap]

def pow (s : List X) (a : Mat X) : Nat → Mat X
  | 0 => a
  | 1 => a
  | n+2 => mul s a (pow s a (n+1))

variable {a : Mat X} {n j : Nat}
theorem step (l : List X) (a : Mat X) (hn : 0 < n) :
    pow l a (n+1) = mul l a (pow l a n) := by
  cases n with
  | zero => omega
  | succ => rfl

theorem combine (l : List X) (a : Mat X) (hn : 0 < n) (hj : 0 < j) :
    mul l (pow l a n) (pow l a j) = pow l a (n+j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · subst n; rw [Nat.zero_add,Nat.add_comm,step l a hj]; rfl
    rw [step _ _ (show 0<n by omega),assoc,ih (by omega),Nat.succ_add,step _ _ (by omega : 0<n+j)]

def Sym (a : Mat X) := ∀ x y, a x y = a y x

theorem Sym.powAll (m : Sym a) (l : List X) (n : Nat) : Sym (pow l a n) := by
  induction n with
  | zero => exact m
  | succ n ih =>
    by_cases e : n=0
    · subst n; exact m
    intro x y
    have q : 0<n := by omega
    have z := combine l a q (by decide : 0<1)
    calc
      _ = mul l a (pow l a n) x y := by rw [step _ _ q]
      _ = mul l (pow l a n) (pow l a 1) y x := by
        apply Dye.eq; intro u _
        rw [m x u,ih u y,Nat.mul_comm]; rfl
      _ = _ := by rw [z]

def tr (s : List X) (a : Mat X) (n : Nat) := total s (fun x => pow s a n x x)
end Bridge.Clean.Time.Trace
