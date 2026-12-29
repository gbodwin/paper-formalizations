import ReachabilityPreservers.Trace
namespace ReachabilityPreservers.Run
open FM
variable {I A : Type*} [DecidableEq I]
structure Row (I A : Type*) where
  t : ℚ
  b : Expr I
  z : Trace A

def move (x : I → ℚ) (i : I) (c : ℚ) := fun j => if j=i then x j + c else x j
def slope (i : I) (r : Row I A) := r.b (move 0 i 1) - r.b 0
theorem line {r : Row I A} (h : Aff r.b) (x : I → ℚ) (i : I) (c : ℚ) :
    r.b (move x i c) = r.b x + slope i r*c := by
  have e (y : I → ℚ) (u : ℚ) : move y i u = shift y i u := by
    funext j; by_cases a : j = i <;> simp [move,shift,a]
  obtain ⟨_,w⟩ := h.line i
  rw [slope,e,e,w,w];ring

def combine (i : I) (r s : Row I A) : Row I A :=
  let p := slope i r
  let q := -slope i s
  ⟨q*r.t+p*s.t,fun x => q*r.b x+p*s.b x,fun f => q*r.z f+p*s.z f⟩
def pos (i : I) (S : List (Row I A)) := S.filter fun r => decide (0 < slope i r)
def neg (i : I) (S : List (Row I A)) := S.filter fun r => decide (slope i r < 0)
def project (i : I) (S : List (Row I A)) :=
  S.filter (fun r => decide (slope i r = 0)) ++
  (pos i S).flatMap (fun r => (neg i S).map (combine i r))

def slack (t : ℚ) (x : I → ℚ) (r : Row I A) := r.t*t+r.b x
def holds (S : List (Row I A)) (t : ℚ) (x : I → ℚ) := ∀ r ∈ S, 0 ≤ slack t x r
def limit (i : I) (t : ℚ) (x : I → ℚ) (r : Row I A) := -slack t x r / slope i r
def restore (i : I) (S : List (Row I A)) (t : ℚ) (x : I → ℚ) :=
  match best (limit i t x) (pos i S) with
  | some r => limit i t x r
  | none =>
    match best (fun r => -limit i t x r) (neg i S) with
    | some r => limit i t x r
    | none => 0

variable {S : List (Row I A)} {i : I} {t : ℚ} {x : I → ℚ} {r : Row I A}

theorem positive : r ∈ pos i S ↔ r ∈ S ∧ 0 < slope i r := by simp [pos]
theorem negative : r ∈ neg i S ↔ r ∈ S ∧ slope i r < 0 := by simp [neg]

theorem lift (a : ∀ r ∈ S, Aff r.b) (h : holds (project i S) t x) :
    holds S t (move x i (restore i S t x)) := by
  intro r m
  rw [slack,line (a r m),← add_assoc]
  change 0 ≤ slack t x r + slope i r * restore i S t x
  rcases lt_trichotomy (slope i r) 0 with l|l|l
  · have b : r ∈ neg i S := negative.mpr ⟨m,l⟩
    suffices restore i S t x ≤ limit i t x r by
      have u := (le_div_iff_of_neg l).mp this
      linarith
    unfold restore
    cases e : best (limit i t x) (pos i S) with
    | none =>
      cases w : best (fun s => -limit i t x s) (neg i S) with
      | none => rw [empty w] at b; contradiction
      | some s => exact neg_le_neg_iff.mp ((maximum w).2 r b)
    | some s =>
      have u := (maximum e).1
      have v := (positive.mp u).2
      have y := h (combine i s r) (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨s,u,List.mem_map.mpr ⟨r,b,rfl⟩⟩))
      change limit i t x s ≤ limit i t x r
      rw [limit,limit,div_le_iff₀ v,div_mul_eq_mul_div,le_div_iff_of_neg l]
      simp only [slack,combine] at y ⊢
      linarith
  · rw [l,zero_mul,add_zero]
    exact h r (List.mem_append_left _ (List.mem_filter.mpr ⟨m,decide_eq_true l⟩))
  have b : r ∈ pos i S := positive.mpr ⟨m,l⟩
  suffices limit i t x r ≤ restore i S t x by
    have u := (div_le_iff₀ l).mp this
    linarith
  unfold restore
  cases e : best (limit i t x) (pos i S) with
  | none => rw [empty e] at b; contradiction
  | some s => exact (maximum e).2 r b

end ReachabilityPreservers.Run
