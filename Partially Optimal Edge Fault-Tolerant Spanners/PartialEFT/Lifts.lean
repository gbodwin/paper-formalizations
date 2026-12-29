import PartialEFT.Filtration
import PartialEFT.Transitive

namespace PartialEFT.Suzuki.Wilson
open scoped Pointwise
open Incidence
variable {K G : Type} [Field K] [Group G] [MulAction G (Space K)] {T : Twist K}

abbrev BaseGraph (K G : Type) [Field K] [Group G] [MulAction G (Space K)] :=
  flags G (origin K false) (origin K true)

def plane (c : Chart (BaseGraph K G) T) (x y : K) := (c.left (some (x,y))).val
def dotPoint (c : Chart (BaseGraph K G) T) (t : K) :=
  (c.right (some (none,t))).val

/-- Relations on a single closed cone in the ambient action. -/
structure Lifts (c : Chart (BaseGraph K G) T) where
  s : Bool → G
  sq : ∀ b, s b * s b = 1
  mirror_support : ∀ b, Sparse K (s b) (reflEntry b)
  fixed : ∀ b, s b • origin K b = origin K b
  generate : ∀ g : G, ProductOf (origin K) g
  apex : (c.right none).val = origin K true
  line : (c.left none).val = origin K false
  turn : s true • origin K false = plane c 0 0
  swap : s false • origin K true = dotPoint c 0
  short : ∃ u : G, Sparse K u (rootEntry true) ∧
    ∀ x y, u • plane c x y = plane c (x+1) (y+x)
  long : ∃ u : G, Sparse K u (rootEntry false) ∧ u • dotPoint c 0 = dotPoint c 1
  scalePlane : ∀ a : K, a ≠ 0 → ∃ u : G, Sparse K u (rootEntry true) ∧
    ∀ x y, u • plane c x y = plane c (a*x) (a*T.aut a*y)
  scalePoint : ∀ a : K, a ≠ 0 → ∃ u : G, Sparse K u (rootEntry false) ∧
    u • dotPoint c 1 = dotPoint c a

namespace Lifts
variable {c : Chart (BaseGraph K G) T} (L : Lifts c)

def reached (b : Bool) (z : Set (Space K)) :=
  ∃ u : G, Positive K b u ∧ z = u • L.s b • origin K (!b)

theorem progress {b : Bool} {z : Set (Space K)} {g : G}
    (h : L.reached b z) (hg : Sparse K g (rootEntry b)) : L.reached b (g • z) := by
  obtain ⟨u,hu,rfl⟩ := h
  have e : Positive K b (g*u) := by
    induction hu with
    | one => simpa using (Positive.append Positive.one hg)
    | append _ k ih => rw [← mul_assoc]; exact .append ih k
  exact ⟨g*u,e,by rw [mul_smul]⟩

theorem point (a : K) : L.reached false (dotPoint c a) := by
  have h : L.reached false (dotPoint c 0) := ⟨1,.one,by rw [one_smul]; exact L.swap.symm⟩
  by_cases e : a=0
  · exact e ▸ h
  obtain ⟨u,hu,f⟩ := L.long
  obtain ⟨v,hv,d⟩ := L.scalePoint a e
  rw [← d,← f]
  exact L.progress (L.progress h hu) hv

theorem scale (a : K) (ha : a ≠ 0) {x y : K} (h : L.reached true (plane c x y)) :
    L.reached true (plane c (a*x) (a*T.aut a*y)) := by
  obtain ⟨u,hu,f⟩ := L.scalePlane a ha
  rw [← f]
  exact L.progress h hu

theorem translate (a : K) {x y : K} (h : L.reached true (plane c x y)) :
    L.reached true (plane c (x+a) (y+T.aut a*x)) := by
  by_cases ha : a=0
  · simpa [ha] using h
  have nz : T.aut a ≠ 0 := by simpa using ha
  obtain ⟨u,hu,f⟩ := L.short
  have moved := L.progress (L.scale a⁻¹ (inv_ne_zero ha) h) hu
  rw [f] at moved
  have r := L.scale a ha moved
  rw [mul_add a, mul_inv_cancel_left₀ ha,mul_one,mul_add,map_inv₀,
      show a*T.aut a*(a⁻¹*(T.aut a)⁻¹*y) = y by field_simp,
      show a*T.aut a*(a⁻¹*x) = T.aut a*x by field_simp] at r
  exact r

variable [CharP K 2]
theorem pencil (x y : K) : L.reached true (plane c x y) := by
  have h : L.reached true (plane c 0 0) := ⟨1,.one,by rw [one_smul]; exact L.turn.symm⟩
  have vert : L.reached true (plane c 0 y) := by
    by_cases hy : y=0
    · exact hy ▸ h
    let a := T.aut y/y
    have p : T.aut a*a = y := (mul_comm _ _).trans (T.dial y hy).1
    simpa only [zero_add,mul_zero,CharTwo.add_self_eq_zero,p] using
      L.translate a (L.translate a h)
  simpa using L.translate x vert

theorem factor (b : Bool) (g : G) (hg : g • origin K b = origin K b) :
    g • origin K (!b) = origin K (!b) ∨ L.reached b (g • origin K (!b)) := by
  let e : MulAction.orbit G (origin K false,origin K true) :=
    ⟨g • (origin K false,origin K true),MulAction.mem_orbit_iff.mpr ⟨g,rfl⟩⟩
  cases b with
  | true =>
    obtain ⟨d,h⟩ := c.atApex e (Subtype.ext (hg.trans L.apex.symm))
    change g • origin K false = origin K false ∨ L.reached true (g • origin K false)
    have eq : g • origin K false = (c.left d).val := congrArg Subtype.val h
    rw [eq]
    rcases d with _|⟨x,y⟩
    · exact .inl L.line
    · exact .inr (L.pencil x y)
  | false =>
    have l : (BaseGraph K G).point e = c.left none := Subtype.ext (hg.trans L.line.symm)
    obtain ⟨p,h⟩ := c.onGenerator none e l
    obtain ⟨t,rfl⟩ := (T.line_iff _ _).mp ((c.span _ _).mpr ⟨e,l,h⟩)
    change g • origin K true = origin K true ∨ L.reached false (g • origin K true)
    have eq : g • origin K true = (c.right (leaf none t)).val := congrArg Subtype.val h
    rw [eq]
    cases t with
    | none => exact .inl L.apex
    | some a => exact .inr (L.point a)

def data : Data K G :=
  ⟨L.s,L.sq,L.mirror_support,L.fixed,L.generate,L.factor⟩

end Lifts

theorem from_lifts (h : ∀ i, ∃ (H : Candidate i) (c : Chart (model i H) (twist i)),
    Nonempty (Lifts (G := H) c)) : Geometry := by
  apply geometry
  intro i
  obtain ⟨H,c,⟨l⟩⟩ := h i
  exact ⟨H,⟨l.data⟩,⟨c⟩⟩

end PartialEFT.Suzuki.Wilson
