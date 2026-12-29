import PublicGoods.Oracle
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace PublicGoods
variable {ι : Type} (S : Finset ι)

def restrict (a : Vec ι) : Vec S := fun i => a i
def pad (b : Vec S) : Vec ι := fun i => if hi : i ∈ S then b ⟨i,hi⟩ else 0

@[simp] theorem pad_val (b : Vec S) (i : S) : pad S b i.val = b i := by
  simp [pad,i.prop]

theorem pad_sup (b : Vec S) : Economy.Supported (S : Set ι) (pad S b) :=
  fun i hi => by simp [pad,show i ∉ S from hi]

theorem pad_restrict {a : Vec ι} (h : Economy.Supported (S : Set ι) a) :
    pad S (restrict S a) = a := by
  ext i
  by_cases hi : i ∈ S
  · simp [pad,restrict,hi]
  simp [pad,hi,h i hi]

theorem pad_le {a : Vec ι} (ha : 0 ≤ a) {b : Vec S} (hb : b ∈ Icc 0 (restrict S a)) :
    pad S b ∈ Icc 0 a := by
  constructor <;> intro i
  · by_cases hi : i ∈ S
    · simpa [pad,hi] using hb.1 ⟨i,hi⟩
    simp [pad,hi]
  by_cases hi : i ∈ S
  · simpa [pad,restrict,hi] using hb.2 ⟨i,hi⟩
  simpa [pad,hi] using ha i

theorem pad_box {b : Vec S} (hb : b ∈ Box) : pad S b ∈ Box :=
  pad_le S (a := 1) zero_le_one hb

theorem pad_cont : Continuous (pad S) := by
  apply continuous_pi; intro i
  by_cases hi : i ∈ S <;> simp [pad,hi,continuous_apply,continuous_const]

theorem restrict_box {a : Vec ι} (ha : a ∈ Box) : restrict S a ∈ Box :=
  ⟨fun i => ha.1 i,fun i => ha.2 i⟩

namespace Economy
variable [Fintype ι]
def project (E : Economy ι) : Economy S where
  u b := restrict S (E.u (pad S b))
  range := fun _ h => restrict_box S (E.range (pad_box S h))
  cont := (show Continuous (restrict S) from continuous_pi fun i => continuous_apply i.val).comp_continuousOn
     (E.cont.comp (pad_cont S).continuousOn (fun _ h => pad_box S h))
  ext := by
    intro x y hx hy h i he
    apply E.ext (pad_box S hx) (pad_box S hy)
    · constructor
      · intro j
        by_cases hj : j ∈ S
        · simpa [pad,hj] using h.le ⟨j,hj⟩
        simp [pad,hj]
      intro hle
      exact h.not_ge fun j => by simpa using hle j.val
    simpa using he
  conc := by
    intro i
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy a b ha hb he
    have hm : pad S (a • x + b • y) = a • pad S x + b • pad S y := by
      ext j
      by_cases hj : j ∈ S <;> simp [pad,hj]
    simp only [restrict,hm]
    exact (E.conc i).2 (pad_box S hx) (pad_box S hy) ha hb he

theorem project_bound (E : Economy ι) {a : Vec ι} (ha : a ∈ Box) :
    (E.project S).u (restrict S a) ≤ restrict S (E.u a) := by
  intro i
  have hl := pad_le S ha.1 (b := restrict S a) ⟨(restrict_box S ha).1,le_rfl⟩
  exact E.own_mono ⟨hl.1,hl.2.trans ha.2⟩ ha hl.2 i.val (by simp [restrict])

theorem project_possible {E : Economy ι} {a b : Vec ι} (h : E.Possible a (E.u a) b)
    (hs : Supported (S : Set ι) b) :
    (E.project S).Possible (restrict S a) (restrict S (E.u a)) (restrict S b) := by
  refine ⟨⟨fun i => h.1.1 i,fun i => h.1.2 i⟩, ?_⟩
  intro i hi
  change E.u a i < E.u (pad S (restrict S b)) i
  rw [pad_restrict S hs]
  exact h.2 i hi
end Economy
end PublicGoods
