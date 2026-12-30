import Sums
set_option autoImplicit false
namespace Bridge.Clean.Dye
variable {X Y : Type} {d : Nat} {s : List X} {F G : (X → Nat) → Nat}

/-- Sum over d-colorings of the listed coordinates. -/
noncomputable def sumD (d : Nat) : List X → ((X → Nat) → Nat) → Nat
  | [], F => F (fun _ => 0)
  | x::s, F => sumD d s (fun f => total (List.range d) (fun i => F (paint f x i)))

theorem sMon (d : Nat) (s : List X) (h : ∀ f, F f ≤ G f) : sumD d s F ≤ sumD d s G := by
  induction s generalizing F G with
  | nil => exact h _
  | cons x s ih => exact ih (fun f => mon fun _ _ => h _)

theorem sConst (d : Nat) (s : List X) (c : Nat) :
    sumD d s (fun _ => c) = d^s.length*c := by
  induction s generalizing c with
  | nil => simp [sumD]
  | cons x s ih => simp [sumD,const,ih,Nat.pow_succ,Nat.mul_assoc]

theorem sScale (d : Nat) (s : List X) (c : Nat) (F : (X → Nat) → Nat) :
    sumD d s (fun f => c*F f) = c*sumD d s F := by
  induction s generalizing F with
  | nil => rfl
  | cons x s ih => simp only [sumD,scale,ih]

theorem sSwap (d : Nat) (s : List X) (t : List Y) (F : (X → Nat) → Y → Nat) :
    sumD d s (fun f => total t (F f)) = total t (fun y => sumD d s (fun f => F f y)) := by
  induction s generalizing F with
  | nil => rfl
  | cons x s ih =>
    rw [sumD]
    have a : (fun f => total (List.range d) (fun i => total t (F (paint f x i)))) =
        fun f => total t (fun y => total (List.range d) (fun i => F (paint f x i) y)) := by
      funext f; exact swap _ _ _
    rw [a,ih]
    rfl

theorem condition {x : X} {i : Nat} (hx : x ∈ s) (hi : i ∈ List.range d)
    (F : (X → Nat) → Nat) :
    sumD d s (fun f => F (paint f x i)) =
      d*sumD d s (fun f => flag (f x = i)*F f) := by
  induction s generalizing F with
  | nil => simp at hx
  | cons y s ih =>
    rw [sumD,sumD]
    by_cases e : y=x
    · subst y
      simp only [twice,same,onlyOne hi List.nodup_range,const,List.length_range,sScale]
    have a : (fun f => total (List.range d) (fun j => F (paint (paint f y j) x i))) =
        fun f => total (List.range d) (fun j => F (paint (paint f x i) y j)) := by
      funext f; exact eq (fun j _ => by rw [commute f j i e])
    rw [a,ih ((List.mem_cons.mp hx).resolve_left (Ne.symm e))
      (fun f => total (List.range d) (fun j => F (paint f y j)))]
    simp only [away _ _ (Ne.symm e),scale]

theorem two {x y : X} {i : Nat} (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y)
    (hi : i ∈ List.range d) (F : (X → Nat) → Nat) :
    sumD d s (fun f => F (paint (paint f x i) y i)) =
      d*d*sumD d s (fun f => flag (f y = i)*(flag (f x = i)*F f)) := by
  rw [condition hx hi (fun f => F (paint f y i)),Nat.mul_assoc]
  have a : (fun f => flag (f x = i)*F (paint f y i)) =
      fun f => flag (paint f y i x = i)*F (paint f y i) := by
    funext f; rw [away _ _ ne]
  rw [a,condition hy hi (fun f => flag (f x = i)*F f)]

end Bridge.Clean.Dye
