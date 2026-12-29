import PathDiscrepancy.Hops

/-! Lemma 6.5 in the expanded drawing. The argument pairs successive
steps in their strip. The recentered energies from 6.9 telescope via
height differences. Equality forces the entire vertex sequence. -/
namespace PathDiscrepancy.Drawing
open Ordered
variable {V R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a : V → V → Prop} {l : V → ℕ} {w : V → V → R}

structure Strips (a : V → V → Prop) (l : V → ℕ) (w : V → V → R) where
  height : V → R
  width : ℕ → R
  slope : V → V → R
  layers : consecutive a l
  nn : ∀ x y, a x y → 0 ≤ w x y
  unique : ∀ x y, l x = l y → height x = height y → x = y
  pos : ∀ x y, a x y → l y = l x + 1 → 0 < width (l x)
  step : ∀ x y, a x y → l y = l x + 1 → height y - height x = width (l x) * slope x y
  energy : ∀ x y, a x y → l y = l x + 1 → w x y = width (l x) * (slope x y)^2

variable (g : Strips a l w) (b : R)

/-- For every edge of the designated path, compare against every possible
forward step in the same strip, including edges from other starting points. -/
def closest (x y : V) := ∀ u v, a u v → l u = l x → l v = l u + 1 →
  |g.slope x y - b| ≤ |g.slope u v - b| ∧
  (|g.slope x y - b| = |g.slope u v - b| → g.slope x y = g.slope u v)

def adjusted (x y : V) := w x y - 2*b*(g.height y - g.height x)

omit [IsStrictOrderedRing R] in
theorem identity {x y : V} (h : a x y) (e : l y = l x + 1) :
    adjusted g b x y = g.width (l x) * ((g.slope x y - b)^2 - b^2) := by
  rw [adjusted,g.energy x y h e,g.step x y h e]
  ring

theorem compare_edge {x y u v : V}
    (xy : a x y) (uv : a u v) (e : l y = l x + 1) (f : l v = l u + 1)
    (strip : l u = l x) (best : closest g b x y) :
    adjusted g b x y ≤ adjusted g b u v ∧
    (adjusted g b x y = adjusted g b u v → x = u → y = v) := by
  obtain ⟨le,eq⟩ := best u v uv strip f
  have positive := g.pos x y xy e
  rw [identity g b xy e,identity g b uv f,strip]
  refine ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right (sq_le_sq.mpr le) _) positive.le,?_⟩
  intro same heads
  have sq := sub_left_inj.mp ((mul_right_inj' positive.ne').mp same)
  have sl := eq (sq_eq_sq_iff_abs_eq_abs _ _ |>.mp sq)
  subst u
  apply g.unique _ _ (e.trans f.symm)
  have sameStep : g.height y - g.height x = g.height v - g.height x := by
    rw [g.step x y xy e,g.step x v uv f,sl]
  exact sub_left_inj.mp sameStep

def adjustedPath (s t : V) (p : List V) := cost w p - 2*b*(g.height t - g.height s)

omit [IsStrictOrderedRing R] in
theorem telescope (x y t : V) (p : List V) :
    adjustedPath g b x t (x::y::p) = adjusted g b x y + adjustedPath g b y t (y::p) := by
  unfold adjustedPath adjusted
  rw [cost]
  ring

theorem compare_path {x u t : V} {p q : List V}
    (hp : route a x t (x::p)) (hq : route a u t (u::q))
    (rp : up l (x::p)) (rq : up l (u::q))
    (strip : l u = l x) (best : (x::p).IsChain (closest g b)) :
    adjustedPath g b x t (x::p) ≤ adjustedPath g b u t (u::q) ∧
    (adjustedPath g b x t (x::p) = adjustedPath g b u t (u::q) → x = u → x::p = u::q) := by
  induction p generalizing x u q with
  | nil =>
    have len := (step_count g.layers hp).2.mpr rp
    have len' := (step_count g.layers hq).2.mpr rq
    have e : x = t := Option.some.inj hp.2.1
    have empty : q = [] := by
      simp only [steps,List.length_cons,List.length_nil] at len len'
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst q
    have f : u = t := Option.some.inj hq.2.1
    subst x u
    exact ⟨le_rfl,fun _ _ => rfl⟩
  | cons y p ih =>
    cases q with
    | nil =>
      have len := (step_count g.layers hp).2.mpr rp
      have len' := (step_count g.layers hq).2.mpr rq
      simp only [steps,List.length_cons,List.length_nil] at len len'
      omega
    | cons v q =>
      obtain ⟨ex,tx⟩ := List.isChain_cons_cons.mp rp
      obtain ⟨eu,tu⟩ := List.isChain_cons_cons.mp rq
      obtain ⟨opt,rest⟩ := List.isChain_cons_cons.mp best
      obtain ⟨le,eq⟩ := compare_edge g b (List.isChain_cons_cons.mp hp.2.2).1
        (List.isChain_cons_cons.mp hq.2.2).1 ex eu strip opt
      have same : l v = l y := by rw [eu,ex,strip]
      obtain ⟨le',eq'⟩ := ih (tail_route hp) (tail_route hq) tx tu same rest
      rw [telescope,telescope]
      refine ⟨add_le_add le le',?_⟩
      intro h heads
      have hy : y = v := eq (by linarith) heads
      have ht := eq' (by linarith) hy
      exact congrArg₂ List.cons heads ht

theorem drawing_unique {s t : V} {p : List V} (h : route a s t p)
    (nd : p.Nodup) (rp : up l p) (best : p.IsChain (closest g b))
    {W : R} (large : cost w p < W) :
    uniqueSimple a (fun x y => w x y + W) s t p := by
  apply shift_unique g.layers g.nn h nd rp large
  intro q hq rq diff
  cases p with
  | nil => simp [route] at h
  | cons x p =>
    cases q with
    | nil => simp [route] at hq
    | cons u q =>
      have hx : x = s := Option.some.inj h.1
      have hu : u = s := Option.some.inj hq.1
      subst x u
      obtain ⟨le,eq⟩ := compare_path g b h hq rp rq rfl best
      have strict := lt_of_le_of_ne le (fun e => diff (eq e rfl).symm)
      simpa [adjustedPath] using strict

end PathDiscrepancy.Drawing
