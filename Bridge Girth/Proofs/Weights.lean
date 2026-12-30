import Closed
set_option autoImplicit false
namespace Bridge.Clean.Time.Trace
open Dye
variable {X Y P : Type} {s : List X}

variable {l u : List X} {G : X → X → Prop} {d k D : Nat} {ps : List P}
  {f : P → X → Nat} {x y : X}

noncomputable def deg (l : List X) (x : X) := mass l id x

structure Frame (u l : List X) (G : X → X → Prop) (ps : List P) (f : P → X → Nat)
    (k d : Nat) : Prop where
  nd : u.Nodup
  sub : l ⊆ u
  pop : 0 < l.length
  sym : ∀ x y, G x y → G y x
  active : ∀ x y, G x y → x ∈ l
  bound : ∀ x ∈ l, d ≤ deg l x
  size : ∀ x ∈ l, count u (G x) = deg l x
  separate : ∀ x y, G x y → hit ps f x y = 0
  two : ∀ x y z, G x z → G y z → x ≠ y → hit ps f x y = 0
  diag : ∀ x, hit ps f x x ≤ 2
  cycle : ∀ a : Mat X, (∀ x y, 0 < a x y → G x y) → noClean a (hit ps f) k

theorem denominators (l : List X) (g : X → Nat) (h : ∀ x ∈ l, 0<g x) :
    ∃ D, 0<D ∧ ∀ x ∈ l, g x ∣ D := by
  induction l with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons x l ih =>
    obtain ⟨b,p,w⟩ := ih (fun y m => h y (List.mem_cons_of_mem _ m))
    refine ⟨g x*b,Nat.mul_pos (h _ (by simp)) p,?_⟩
    intro y m
    rcases List.mem_cons.mp m with rfl|a
    · exact Nat.dvd_mul_right _ _
    exact Nat.dvd_mul_left_of_dvd (w _ a) _

theorem degreePos (a : x ∈ l) : 0<deg l x :=
  List.length_pos_of_mem (sel.mpr ⟨a,rfl⟩)

noncomputable def kernel (G : X → X → Prop) (w : X → Nat) : Mat X :=
  fun x y => flag (G x y)*(w x*w y)

variable {w : X → Nat}
theorem supported (g : 0 < kernel G w x y) : G x y := by
  apply Classical.byContradiction; intro n; simp [kernel,flag,n] at g

theorem Frame.symmetric (b : Frame u l G ps f k d) (w : X → Nat) : Sym (kernel G w) := by
  intro x y
  have iff : G x y ↔ G y x := ⟨b.sym x y,b.sym y x⟩
  unfold kernel
  rw [propext iff,Nat.mul_comm (w x)]

theorem Frame.row (b : Frame u l G ps f k d) (balance : ∀ x ∈ l, deg l x * w x = D)
    (m : x ∈ l) : total l (kernel G w x) = D*D := by
  have e := flatten l id u b.nd (fun _ a => b.sub a) (kernel G w x)
  change total l (kernel G w x) = total u (fun y => deg l y*kernel G w x y) at e
  rw [e]
  have e' : ∀ y ∈ u, deg l y*kernel G w x y = flag (G x y)*(w x*D) := by
    intro y _
    by_cases h : G x y
    · have q := balance y (b.active _ _ (b.sym _ _ h))
      unfold kernel
      rw [← q]; ac_rfl
    simp [kernel,flag,h]
  rw [Dye.eq e',scaleR,flags,b.size x m,← Nat.mul_assoc,balance x m]

theorem Frame.localStep (b : Frame u l G ps f k d)
    (balance : ∀ x ∈ l, deg l x * w x = D)
    (m : x ∈ l) :
    d * (deg l x * pow l (kernel G w) 2 x x) ≤ (D*D)*(D*D) := by
  let a := kernel G w
  have termwise : ∀ z ∈ l, d*(deg l x*(a x z * a z x)) ≤ (D*D)*a x z := by
    intro z hz
    have low : d*w z ≤ D := Nat.le_trans (Nat.mul_le_mul_right _ (b.bound _ hz))
      (Nat.le_of_eq (balance _ hz))
    have price : d*(deg l x*a z x) ≤ D*D := by
      by_cases h : G z x
      · simp only [a,kernel,flag,ite_eq_left h,Nat.one_mul]
        calc
          _ = (d*w z)*(deg l x*w x) := by ac_rfl
          _ ≤ _ := by rw [balance _ m]; exact Nat.mul_le_mul_right _ low
      simp [a,kernel,flag,h]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : d*(deg l x*(a x z*a z x)) =
      d*(deg l x*a z x)*a x z)) (Nat.mul_le_mul_right _ price)
  have le := mon termwise
  rw [scale,scale,scale,show total l (a x) = D*D from b.row balance m] at le
  exact le

theorem Frame.low (b : Frame u l G ps f k d) (balance : ∀ x ∈ l, deg l x * w x = D) :
    d * tr l (kernel G w) 2 ≤ u.length*((D*D)*(D*D)) := by
  unfold tr
  have e := flatten l id u b.nd (fun _ a => b.sub a)
    (fun x => pow l (kernel G w) 2 x x)
  simp only [id_eq] at e
  rw [e,← scale,← Dye.const]
  apply mon
  intro x _
  by_cases h : x ∈ l
  · exact b.localStep balance h
  have z : mass l id x = 0 := by
    unfold mass count
    rw [List.eq_nil_of_length_eq_zero (l:=select l (fun y => id y=x)) (by
      rw [List.length_eq_zero_iff]
      apply List.eq_nil_iff_forall_not_mem.mpr
      rintro y m
      obtain ⟨a,rfl⟩ := sel.mp m; exact h a)]
    rfl
  simp [z]
end Bridge.Clean.Time.Trace
