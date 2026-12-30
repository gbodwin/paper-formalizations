import WireGap
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

variable (q : Query F J)
def layer (l t h i : ℕ) (H : V → ℕ) (u : V) :=
  i*t+(i-1)*h + if 0 < i ∧ i<2*l then if i%2=0 then h-H u else H u else 0

theorem steady {i : ℕ} (hi : i < 2*l) {u : V} {H : V → ℕ}
    (a : i%2=0 → H u=0) (b : i%2≠0 → H u=h) :
    layer l t h (i+1) H u = layer l t h i H u + t := by
  unfold layer
  rw [Nat.succ_mul,Nat.add_sub_cancel]
  have z : i*h=(i-1)*h+(if i=0 then 0 else h) := by
    cases i <;> simp [Nat.succ_mul]
  by_cases w : i%2=0
  · rw [a w];split_ifs at z ⊢ <;> omega
  rw [b w];split_ifs at z ⊢ <;> omega

theorem bridge (H : V → ℕ) (a : ∀ x, H (P.left x)=0) (b : ∀ y, H (P.right y)=h)
    {i} (hi : i<2*l) {x y : Site F J} {u} (e : goes F J P i x y u) :
    layer l t h (i+1) H u = layer l t h i H u + t := by
  apply steady hi
  · intro z
    rw [goes,ite_eq_left z] at e
    obtain ⟨m,rfl,_⟩ := e;exact a m
  intro z
  rw [goes,ite_eq_right z] at e
  obtain ⟨m,rfl,_⟩ := e;exact b m

theorem layers {H : V → ℕ} {i} (u : 0 < i) (v : i<2*l) {x y}
    (e : near (H x) (H y)) : near (layer l t h i H x) (layer l t h i H y) := by
  unfold near at *
  simp only [layer,ite_eq_left (And.intro u v)]
  split <;> omega

def value (t h D : ℕ) (H R : V → ℕ) (i : ℕ) (x : Site F J) (u : V) :=
  if x=site F J q i then layer l t D i R u else
    layer l t h i H u + if reached F J q i x then 0 else 2*t

theorem exterior (H R : V → ℕ) (i : ℕ) (s : i=0 ∨ i=2*l) (x : Site F J) (u v : V) :
    value F J q t h D H R i x u=value F J q t h D H R i x v := by
  have f : ¬(0 < i ∧ i<2*l) := by omega
  simp only [value,layer,ite_eq_right f]

theorem between {H R : V → ℕ} (le : h≤D) (slack : (2*l-1)*(D-h)≤2*t)
    (bracket : ∀ u, H u ≤ R u ∧ R u ≤ H u+(D-h))
    {i} (hi : i ≤ 2*l) (x : Site F J) (u : V) :
    layer l t h i H u ≤ value F J q t h D H R i x u ∧
      value F J q t h D H R i x u ≤ layer l t h i H u+2*t := by
  unfold value
  split
  · have s := bracket u
    have a : (i-1)*D=(i-1)*h+(i-1)*(D-h) := by
      rw [← mul_add,Nat.add_sub_of_le le]
    have b := Nat.mul_le_mul_right (D-h) (show i-1≤2*l-1 by omega)
    unfold layer
    by_cases g : 0 < i ∧ i<2*l
    · have m := Nat.mul_le_mul_right (D-h) (show i≤2*l-1 by omega)
      have z : i*(D-h)=(i-1)*(D-h)+(D-h) := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel g.1]
      rw [ite_eq_left g,ite_eq_left g];split <;> omega
    rw [ite_eq_right g,ite_eq_right g];omega
  split <;> omega

theorem room (hl : 2≤l) {H R : V → ℕ} (a : ∀ x, H (P.left x)=0) (b : ∀ y, H (P.right y)=h)
    (s : R (P.left q.a)=0) (w : R (P.right q.b)=D)
    (le : h≤D) (slack : (2*l-1)*(D-h)≤2*t)
    (bra : ∀ u, H u ≤ R u ∧ R u ≤ H u+(D-h)) :
    Room F J P (value F J q t h D H R) t := by
  intro i hi x y c e
  have base := bridge F J P (t:=t) H a b hi e
  have u := between F J q le slack bra hi.le x c
  have v := between F J q le slack bra (i:=i+1) hi y c
  refine ⟨?_,by omega⟩
  by_cases g : reached F J q i x
  · by_cases z : y=site F J q (i+1)
    · obtain ⟨f,j⟩ := force F J P q hl hi e g z
      simp only [value,f,z,ite_true,j]
      exact (steady hi (fun k => by rw [target,ite_eq_left k,s])
        (fun k => by rw [target,ite_eq_right k,w])).le
    have m : reached F J q (i+1) y := Modular21.trans F J g (step F J P e)
    rw [value,ite_eq_right z,ite_eq_left m];omega
  have n : x ≠ site F J q i := by
    rintro rfl
    exact g (directed F J q (Nat.zero_le _))
  conv_rhs => rw [value,ite_eq_right n,ite_eq_right g]
  omega
end Tower
end
