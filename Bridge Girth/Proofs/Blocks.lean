import Count
set_option autoImplicit false
namespace Bridge.Clean
variable {X Y : Type}

/-- R is a strict total order inside each nonempty fiber of f. -/
structure Side (s : List X) (f : X → Y) (R : X → X → Prop) : Prop where
  same : ∀ {x y}, R x y → f x = f y
  irr : ∀ {x}, ¬ R x x
  trans : ∀ {x y z}, R x y → R y z → R x z
  total : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x ≠ y → R x y ∨ R y x

noncomputable def pos (s : List X) (R : X → X → Prop) (x : X) :=
  count s (fun z => R z x)

noncomputable def tag (s : List X) (f : X → Y) (R : X → X → Prop) (C : Nat) (x : X) :=
  (f x, pos s R x / C)

variable {s : List X} {f : X → Y} {R : X → X → Prop} {C : Nat}

theorem Side.earlier (h : Side s f R) {x y : X} (hx : x ∈ s) (xy : R x y) :
    pos s R x < pos s R y :=
  strict (fun _ _ a => h.trans a xy) hx h.irr xy

theorem Side.blockOrder (h : Side s f R) {x y : X} (hx : x ∈ s) (hy : y ∈ s)
    (eq : f x = f y) (lt : (tag s f R C x).2 < (tag s f R C y).2) : R x y := by
  have ne : x ≠ y := by intro e; subst y; exact Nat.lt_irrefl _ lt
  rcases h.total x hx y hy eq ne with a|a
  · exact a
  · exact False.elim (Nat.not_lt.mpr (Nat.div_le_div_right
      (Nat.le_of_lt (h.earlier hy a))) lt)

theorem Side.cap (h : Side s f R) (nd : s.Nodup) (hc : 0 < C) (b : Y × Nat) :
    mass s (tag s f R C) b ≤ C := by
  let g := fun x => pos s R x % C
  have fit : ∀ x ∈ select s (fun x => tag s f R C x = b), g x ∈ List.range C :=
    fun _ _ => List.mem_range.mpr (Nat.mod_lt _ hc)
  suffices le : mass s (tag s f R C) b ≤ (List.range C).length by simpa using le
  apply cardMap (sub.nodup nd) _ fit
  intro x hx y hy eq
  obtain ⟨xs,xe⟩ := sel.mp hx
  obtain ⟨ys,ye⟩ := sel.mp hy
  obtain ⟨ef,ed⟩ := Prod.mk.inj (xe.trans ye.symm)
  have same : pos s R x = pos s R y := by
    change pos s R x / C = pos s R y / C at ed
    change pos s R x % C = pos s R y % C at eq
    have a := Nat.div_add_mod (pos s R x) C
    rw [ed,eq,Nat.div_add_mod] at a
    exact a.symm
  by_cases ne : x = y
  · exact ne
  rcases h.total x xs y ys ef ne with a|a
  · have := h.earlier xs a; omega
  · have := h.earlier ys a; omega

/-- List the noninitial block indices. A final empty block is harmless. -/
noncomputable def extra (s : List X) (f : X → Y) (C : Nat) (ys : List Y) :=
  ys.flatMap fun y => (List.range (mass s f y / C)).map (fun i => (y,i+1))

theorem extraCount (ys : List Y) (nd : ys.Nodup) (s : List X) (f : X → Y) (C : Nat) :
    (extra s f C ys).length * C ≤ s.length := by
  induction ys generalizing s with
  | nil => simp [extra]
  | cons a ys ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp nd
    let t := select s (fun x => f x ≠ a)
    have rest : extra t f C ys = extra s f C ys := by
      unfold extra
      rw [List.flatMap_def,List.flatMap_def]
      congr 1
      apply List.map_congr_left
      intro y hy
      have ne : y ≠ a := by intro e; subst y; exact ha hy
      rw [show mass t f y = mass s f y from massOther s f ne]
    have le := ih hs t
    rw [rest] at le
    have eq : mass s f a + t.length = s.length := part s (fun x => f x = a)
    have div := Nat.div_mul_le_self (mass s f a) C
    unfold extra at *
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,Nat.add_mul]
    omega

/-- First blocks and later blocks each fit the budget. Keep whichever carries
more of the *currently available* incidences, with ranks fixed on s. -/
theorem Side.sample (h : Side s f R) {ys : List Y} (nd : ys.Nodup)
    (cover : ∀ x ∈ s, f x ∈ ys) (hc : 0 < C) (space : s.length ≤ ys.length * C)
    {t : List X} (ts : t.Sublist s) :
    ∃ (us : List (Y × Nat)) (u : List X), us.Nodup ∧ us.length ≤ ys.length ∧
      u.Sublist t ∧ t.length ≤ 2*u.length ∧ ∀ x ∈ u, tag s f R C x ∈ us := by
  let P := fun x => (tag s f R C x).2 = 0
  have sum := part t P
  by_cases more : t.length ≤ 2 * count t P
  · obtain ⟨l,d,le,inc⟩ := distinctCover (ys.map fun y => (y,0))
    refine ⟨l,select t P,d,by simpa using le,sub,more,?_⟩
    intro x hx
    obtain ⟨xt,zero⟩ := sel.mp hx
    exact inc (List.mem_map.mpr ⟨_,cover x (ts.subset xt),Prod.ext rfl zero.symm⟩)
  · obtain ⟨l,d,le,inc⟩ := distinctCover (extra s f C ys)
    have bound := Nat.le_of_mul_le_mul_right (Nat.le_trans (extraCount ys nd s f C) space) hc
    refine ⟨l,select t (fun x => ¬P x),d,Nat.le_trans le bound,sub,?_,?_⟩
    · change t.length ≤ 2 * count t (fun x => ¬P x)
      omega
    intro x hx
    obtain ⟨xt,nz⟩ := sel.mp hx
    have lt : pos s R x ≤ mass s f (f x) := weaker (fun _ _ r => h.same r)
    have leq := Nat.div_le_div_right (c := C) lt
    change pos s R x / C ≠ 0 at nz
    have positive := Nat.pos_of_ne_zero nz
    apply inc
    exact List.mem_flatMap.mpr ⟨_,cover x (ts.subset xt), List.mem_map.mpr
      ⟨pos s R x / C - 1,List.mem_range.mpr (by omega),Prod.ext rfl
        (show pos s R x / C - 1 + 1 = pos s R x / C by omega)⟩⟩
end Bridge.Clean
