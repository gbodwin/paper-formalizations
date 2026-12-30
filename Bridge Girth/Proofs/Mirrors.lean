import WalkSum
set_option autoImplicit false
namespace Bridge.Clean.Time.Trace
open Dye
variable {X Y P : Type} {s : List X}

def dot (s : List X) (a b : Mat X) := total s (fun x => total s (fun y => a x y*b x y))
def split (s : List X) (a b : Mat X) (f : X → Nat) : Mat X :=
  fun x y => total s (fun u => a u x * b u y * f u)
def marked (s : List X) (a b : Mat X) (f : X → Nat) :=
  total s (fun u => total s (fun v => a u v*b u v*(f u*f v)))

theorem dotBound (l : List X) (a b : Mat X) : 2*dot l a b ≤ dot l a a + dot l b b := by
  unfold dot
  simp only [← scale,← add]
  exact mon fun _ _ => mon fun _ _ => twice_prod _ _

theorem unroll (l : List X) (a b c d : Mat X) (f : X → Nat)
    (hc : Sym c) (hd : Sym d) :
    dot l (split l a b f) (split l c d f) = marked l (mul l a c) (mul l b d) f := by
  unfold dot split marked mul
  simp only [← scale,← scaleR]
  conv => lhs; arg 2; ext x; rw [swap]
  rw [swap]
  conv => rhs; rw [swap]
  apply Dye.eq; intro u _
  conv => lhs; arg 2; ext x; rw [swap]
  rw [swap]
  apply Dye.eq; intro v _
  rw [swap]
  apply Dye.eq; intro x _
  apply Dye.eq; intro y _
  rw [hc u y,hd u x]
  ac_rfl

variable {a : Mat X}
theorem midpoint (l : List X) (m : Sym a) (f : X → Nat)
    {b c d e : Nat} (p : 0<b) (q : 0<c) (r : 0<d) (t : 0<e) :
    2*marked l (pow l a (b+d)) (pow l a (c+e)) f ≤
      marked l (pow l a (b+b)) (pow l a (c+c)) f +
      marked l (pow l a (d+d)) (pow l a (e+e)) f := by
  have h := dotBound l (split l (pow l a b) (pow l a c) f) (split l (pow l a d) (pow l a e) f)
  rw [unroll _ _ _ _ _ f (m.powAll l d) (m.powAll l e),
      unroll _ _ _ _ _ f (m.powAll l b) (m.powAll l c),
      unroll _ _ _ _ _ f (m.powAll l d) (m.powAll l e),
      combine l a p r,combine l a q t,combine l a p p,combine l a q q,
      combine l a r r,combine l a t t] at h
  exact h

def hit (ps : List P) (f : P → X → Nat) : Mat X :=
  fun x y => total ps (fun p => f p x * f p y)
theorem hitSym (ps : List P) (f : P → X → Nat) : Sym (hit ps f) := by
  intro x y; apply Dye.eq; intro _ _; exact Nat.mul_comm _ _

def offset (l : List X) (a R : Mat X) (n j : Nat) :=
  total l (fun x => total l (fun y => pow l a j x y*pow l a (n-j) x y*R x y))

theorem offsetSum (l : List X) (a : Mat X) (ps : List P) (f : P → X → Nat) (n j : Nat) :
    offset l a (hit ps f) n j =
      total ps (fun p => marked l (pow l a j) (pow l a (n-j)) (f p)) := by
  unfold offset hit marked
  simp only [← scale]
  conv => lhs; arg 2; ext; rw [swap]
  rw [swap]

theorem flipOffset (l : List X) (a R : Mat X) {n j : Nat} (h : j ≤ n) :
    offset l a R n j = offset l a R n (n-j) := by
  unfold offset; rw [Nat.sub_sub_self h]
  apply Dye.eq; intro _ _; apply Dye.eq; intro _ _
  rw [Nat.mul_comm (pow _ _ j _ _)]

theorem convex (l : List X) (m : Sym a) (ps : List P) (f : P → X → Nat)
    {i b d : Nat} (pb : 0 < b) (pd : 0 < d) (ub : b < i) (ud : d < i) :
    2*offset l a (hit ps f) (2*i) (b+d) ≤
    offset l a (hit ps f) (2*i) (2*b) + offset l a (hit ps f) (2*i) (2*d) := by
  simp only [offsetSum,← scale,← add]
  apply mon; intro x _
  have h := midpoint l m (f x) pb (show 0<i-b by omega) pd (show 0<i-d by omega)
  rw [show 2*i-(b+d)=(i-b)+(i-d) by omega,
    show 2*i-2*b=(i-b)+(i-b) by omega,show 2*i-2*d=(i-d)+(i-d) by omega,
    show 2*b=b+b by omega,show 2*d=d+d by omega]
  exact h

theorem reflect (l : List X) (m : Sym a) (ps : List P) (f : P → X → Nat)
    {i : Nat} (hi : 2 ≤ i) (avoid : ∀ x ∈ l, ∀ y ∈ l, 0 < a x y → hit ps f x y = 0) :
    Reflection i (offset l a (hit ps f) (2*i)) := by
  have z : offset l a (hit ps f) (2*i) 1 = 0 := by
    apply zeroSum; intro x hx; apply zeroSum; intro y hy
    change a x y * _ * _ = 0
    by_cases h : 0<a x y
    · rw [avoid x hx y hy h,Nat.mul_zero]
    rw [show a x y=0 by omega,Nat.zero_mul,Nat.zero_mul]
  refine ⟨⟨z,(flipOffset _ _ _ (by omega : 1 ≤ 2*i)).symm.trans z⟩,
    flipOffset _ _ _ (by omega),?_,?_⟩
  · intro j lo up
    rw [show 2*j=(j-1)+(j+1) by omega]
    exact convex l m ps f (by omega) (by omega) (by omega) (by omega)
  intro j lo up
  rw [show 2*j+1=j+(j+1) by omega]
  exact convex l m ps f lo (by omega) (by omega) (by omega)

end Bridge.Clean.Time.Trace
