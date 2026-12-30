import Alternative
set_option autoImplicit false
namespace Bridge.Clean.Hop.Cone
variable {X Y : Type} {l t : List Y} {a : Y}

variable {F : Y → Form X} {f : Form X} {u v z : X → Int}

theorem inheritClear (clear : ¬ Balance F (a::l)) (good : solves F l u)
    (low : F a u ≤ 0) (high : 0 < F a z) :
    ¬ Balance (fun y => tilt (F a) z (F y)) l := by
  rintro ⟨t,nt,st,zero⟩
  have c : 0 < -(eval F t z) := by
    have d := zero u
    rw [evalTilt] at d
    have p := Int.mul_pos high (pos good st nt)
    apply Int.lt_of_not_ge
    intro bad
    have b := Int.mul_le_mul_of_nonneg_left low (show 0 ≤ eval F t z by omega)
    rw [Int.mul_zero] at b
    omega
  apply clear
  apply repeatList F high c st
  intro w; rw [Int.neg_mul]
  have d := zero w; rw [evalTilt] at d
  omega

theorem dominate (l : List Y) (h : solves F l v) (z : X → Int) :
    ∃ k : Int, 0 ≤ k ∧ ∀ i ≥ k, ∀ y ∈ l, 0 < i*F y v + F y z := by
  induction l with
  | nil => exact ⟨0,by omega,by simp⟩
  | cons x l ih =>
    obtain ⟨k,pk,e⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    refine ⟨max k (1-F x z),by omega,?_⟩
    intro i hi y m
    rcases List.mem_cons.mp m with rfl|m
    · have a := h y (by simp)
      have b := Int.mul_le_mul_of_nonneg_left (show 1 ≤ F y v by omega)
        (show 0 ≤ i by omega)
      rw [Int.mul_one] at b; omega
    exact e _ (by omega) y m

theorem lift (hom : ∀ y ∈ a::l, Hom (F y)) (high : 0 < F a z)
    (res : solves (fun y => tilt (F a) z (F y)) l u) :
    ∃ v, solves F (a::l) v := by
  let d := fun x => F a z * u x + (- F a u) * z x
  have eq : ∀ y ∈ a::l, F y d = tilt (F a) z (F y) u := by
    intro y m
    unfold d tilt
    rw [hom y m,Int.neg_mul,Int.mul_comm (F a u)]; omega
  have exact0 : F a d = 0 := by rw [eq a (by simp)]; simp [tilt]
  have ok : solves F l d :=
    fun y m => by rw [eq y (List.mem_cons_of_mem _ m)]; exact res y m
  obtain ⟨k,_,h⟩ := dominate l ok z
  refine ⟨fun x => k*d x + 1*z x,?_⟩
  intro y m
  rw [hom y m,Int.one_mul]
  rcases List.mem_cons.mp m with rfl|t
  · rw [exact0,Int.mul_zero,Int.zero_add]; exact high
  exact h k (by omega) _ t

theorem direction (hom : Hom (F a)) (clear : ¬ Balance F (a::l)) :
    ∃ z, 0 < F a z := by
  apply Classical.byContradiction
  intro no
  apply clear
  refine ⟨[a],by simp,by simp,?_⟩
  intro v
  let t := fun x => (-1 : Int)*v x + 0*v x
  have h : F a t = -(F a v) := by
    unfold t; rw [hom,Int.neg_one_mul,Int.zero_mul,Int.add_zero]
  have p : ¬ 0 < F a v := fun e => no ⟨v,e⟩
  have q : ¬ 0 < F a t := fun e => no ⟨t,e⟩
  simp [eval]; omega

/-- Strict homogeneous feasibility over integers. A certificate of failure is a
nonempty list of constraints (repetitions allowed) summing identically to zero. -/
theorem gordan (hom : ∀ y ∈ l, Hom (F y)) :
    (∃ u, solves F l u) ↔ ¬ Balance F l := by
  refine ⟨fun ⟨_,h⟩ => excludes h,?_⟩
  induction l generalizing F with
  | nil => exact fun _ => ⟨fun _ => 0,by simp [solves]⟩
  | cons a l ih =>
    intro clear
    have tail : ∀ y ∈ l, Hom (F y) := fun y m => hom y (List.mem_cons_of_mem _ m)
    obtain ⟨u,g⟩ := ih tail (fun ⟨t,n,s,z⟩ =>
      clear ⟨t,n,fun _ m => List.mem_cons_of_mem _ (s m),z⟩)
    by_cases h : 0 < F a u
    · exact ⟨u,fun y m => (List.mem_cons.mp m).elim (fun e => e.symm ▸ h) (g y)⟩
    have ha := hom a (by simp)
    obtain ⟨z,p⟩ := direction ha clear
    obtain ⟨v,w⟩ := ih (F := fun y => tilt (F a) z (F y))
      (fun y m => tilted ha (tail y m) _) (inheritClear clear g (by omega) p)
    exact lift hom p w

end Bridge.Clean.Hop.Cone
