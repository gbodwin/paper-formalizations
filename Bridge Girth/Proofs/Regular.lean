import Lift
set_option autoImplicit false
namespace Bridge.Clean
variable {X Y Z : Type} {s : List X} {f : X → Y} {l : List Y} {n T : Nat}

/-- No division is used in the average comparisons. The last clause gives
lower bounds on support and comparison to the original average in the dense case. -/
structure Regular (s : List X) (f : X → Y) (l : List Y) (n T : Nat) : Prop where
  unique : l.Nodup
  size : 0 < l.length ∧ l.length ≤ n
  cover : ∀ x ∈ s, f x ∈ l
  positive : ∀ y ∈ l, 0 < mass s f y
  average : ∀ y ∈ l, s.length ≤ 32 * (l.length * mass s f y) ∧
    l.length * mass s f y ≤ 32 * s.length
  dense : n ≤ T → n ≤ 32 * l.length ∧
    ∀ y ∈ l, T ≤ 32 * (n * mass s f y) ∧ n * mass s f y ≤ 2*T

theorem minimum (s : List X) (f : X → Y) (l : List Y) (m : Nat)
    (nd : l.Nodup) (bound : ∀ y ∈ l, m ≤ mass s f y) : l.length * m ≤ s.length := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp nd
    let t := select s (fun x => f x ≠ a)
    have le : l.length*m ≤ t.length := by
      apply ih t hl
      intro b hb
      have ne : b ≠ a := by intro e; subst b; exact ha hb
      rw [show mass t f b = mass s f b from massOther s f ne]
      exact bound b (by simp [hb])
    have eq : mass s f a + t.length = s.length := part s (fun x => f x = a)
    have := bound a (by simp)
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem Eligible.map {u : X → Z} {g : Z → Y} (h : Eligible s (fun x => g (u x)) l n T) :
    Eligible (s.map u) g l n T := by
  refine ⟨h.nd,h.budget,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact h.cover x hx
  · intro y hy; rw [massMap]; exact h.bounds y hy

theorem Eligible.regular (h : Eligible s f l n T) (positive : 0 < T) (fraction : T ≤ 16*s.length) :
    Regular s f l n T := by
  have upper := capacity s f l (width T n) h.cover (fun y hy => (h.bounds y hy).2)
  have lower := minimum s f l (floorMass T n + 1) h.nd (fun y hy => (h.bounds y hy).1)
  have pl : 0 < l.length := by
    by_cases hl : l.length = 0
    · rw [hl,Nat.zero_mul] at upper; omega
    · omega
  have pn : 0 < n := Nat.lt_of_lt_of_le pl h.budget
  have gap := Nat.mul_le_mul_left l.length (ratio (T := T) pn)
  rw [Nat.mul_left_comm] at gap
  refine ⟨h.nd,⟨pl,h.budget⟩,h.cover,fun y hy =>
    Nat.lt_of_le_of_lt (Nat.zero_le _) (h.bounds y hy).1,?_,?_⟩
  · intro y hy
    obtain ⟨a,b⟩ := h.bounds y hy
    have m := Nat.mul_le_mul_left l.length (show floorMass T n + 1 ≤ mass s f y from a)
    have M := Nat.mul_le_mul_left l.length b
    omega
  · intro dense
    have cap : n * width T n ≤ 2*T := by
      unfold width
      rw [Nat.mul_succ]
      have := Nat.mul_div_le T n
      omega
    constructor
    · apply Nat.le_of_mul_le_mul_right _ positive
      have a := Nat.mul_le_mul_left n fraction
      have b := Nat.mul_le_mul_left n upper
      have c := Nat.mul_le_mul_left l.length cap
      rw [Nat.mul_left_comm n 16] at a
      rw [Nat.mul_left_comm n l.length] at b
      rw [Nat.mul_left_comm _ 2] at c
      rw [Nat.mul_assoc 32]
      omega
    · intro y hy
      obtain ⟨a,b⟩ := h.bounds y hy
      have m := Nat.lt_mul_div_succ T (Nat.mul_pos (by decide : 0 < 32) pn)
      have u := Nat.mul_le_mul_left (32*n) (show T/(32*n)+1 ≤ mass s f y from a)
      rw [← Nat.mul_assoc]
      exact ⟨Nat.le_trans (Nat.le_of_lt m) u,Nat.le_trans (Nat.mul_le_mul_left n b) cap⟩
end Bridge.Clean
