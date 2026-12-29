import PublicGoods.Batch
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace PublicGoods.Economy.Transport
variable {ι : Type} [Fintype ι] {S : Finset ι} {x : Vec ι} {E : Economy ι}

def TopBox (E : Economy ι) (x : Vec ι) := ∀ y ∈ Icc 0 x, E.u y ≤ E.u x

def atomic (i : ι) : Price ι :=
  (ContinuousLinearMap.proj i : Vec ι →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : Rows ι →L[ℝ] Vec ι)

theorem top_multiplier (h : TopBox E x) (i : ι) : E.Multiplier x (atomic i) 0 := by
  refine ⟨fun _ _ hl => hl i i,rfl,fun Y hY => ?_⟩
  change E.margin x Y i i ≤ 0
  simpa [margin] using sub_nonpos.mpr (h _ (hY i) i)

def sparse : Backend := by
  intro X q
  cases q with
  | floor t => exact solveFloor t
  | gain E a t ha => exact finiteSolver (.gain E a t ha)
  | prices F c hc hn =>
    by_cases h : TopBox F c
    · exact ⟨_,top_multiplier h (Classical.arbitrary _)⟩
    exact finiteSolver (.dual F c hc hn)
  | residual S x p hx => exact solvePack S x p hx

theorem sparse_eq [Nonempty ι] (h : TopBox E x) (hx : x ∈ Box)
    (hn : ∀ y ∈ Icc 0 x, ¬ ∀ i, E.u x i < E.u y i) :
    (sparse (.prices E x hx hn)).val = atomic (Classical.arbitrary ι) := by
  simp [sparse,h]

theorem sparse_drop [Nonempty S] {y : Vec S} {F : Economy S} {p : Price S}
    (hp : F.Multiplier y p 0) (hy : y = 1)
    (ha : p = atomic (Classical.arbitrary S)) (r : PackOut S y p) :
    (positiveSet r.val.2).card + 1 = S.card := by
  subst y
  subst p
  obtain ⟨_,⟨v,hv,rfl⟩,hm⟩ := r
  let i := Classical.arbitrary S
  have hall (j : S) (hj : j ≠ i) : v j = 0 :=
    hv.2.1 j (by change diag j i i = 0; simp [diag,Ne.symm hj])
  obtain ⟨j,hj⟩ := hits_even_zero (multiplier_price hp) hv (pack_iff.mp hm)
  have hji : j = i := by
    by_contra h
    exact one_ne_zero (hj.symm.trans (hall j h) : (1:ℝ) = 0)
  have hi : v i = 1 := hji ▸ hj
  have he : positiveSet (packed S 1 v).2 = S.erase i.val := by
    ext l
    rw [Finset.mem_erase]
    change l ∈ remaining S (1-v) ↔ _
    constructor
    · intro hl
      refine ⟨?_,remaining_sub _ _ hl⟩
      intro h
      subst l
      have ht := (Finset.mem_filter.mp hl).2
      simp [hi] at ht
    rintro ⟨hl,hm'⟩
    let k : S := ⟨l,hm'⟩
    have hk : k ≠ i := fun h => hl (congrArg Subtype.val h)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change 0 < pad S (1-v) k.val
    simp [hall k hk]
  rw [he,Finset.card_erase_add_one i.prop]

variable [Nonempty ι]
def mean (ι : Type) [Fintype ι] [Nonempty ι] : Economy ι where
  u z _ := mass z / Fintype.card ι
  range := by
    intro z hz
    have h0 := mass_strict.monotone hz.1
    have h1 := mass_strict.monotone hz.2
    rw [mass_zero] at h0
    rw [show mass (1 : Vec ι) = (Fintype.card ι : ℝ) by simp [mass]] at h1
    exact ⟨fun _ => div_nonneg h0 (by positivity),fun _ => (div_le_one (by positivity)).mpr h1⟩
  cont := (continuous_pi fun _ => mass_cont.div_const _).continuousOn
  ext := fun _ _ h _ _ => div_lt_div_of_pos_right (mass_strict h) (by positivity)
  conc := by
    intro i
    refine ⟨convex_Icc _ _,?_⟩
    intro x _ y _ r s _ _ _
    simp only [mass,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact le_of_eq (by ring)

theorem mean_top (S : Finset ι) (x : Vec S) : TopBox ((mean ι).project S) x := by
  intro y hy i
  have h : pad S y ≤ pad S x := by
    intro j
    by_cases hj : j ∈ S
    · simpa [pad,hj] using hy.2 ⟨j,hj⟩
    simp [pad,hj]
  exact div_le_div_of_nonneg_right (mass_strict.monotone h) (by positivity)

theorem mean_opt [Nonempty S]
    (g : GainOut ((mean ι).project S) (restrict S 1) (restrict S ((mean ι).u 1))) :
    g.x = 1 ∧ g.value ≤ 0 := by
  let F := (mean ι).project S
  let t := restrict S ((mean ι).u 1)
  have hbox : (1:Vec S) ∈ Icc 0 (restrict S (1 : Vec ι)) := ⟨zero_le_one,le_rfl⟩
  have hl : g.x ≤ (1:Vec S) := g.opt.1.2
  have he : g.x = 1 := by
    by_contra h
    have hp : pad S g.x < pad S 1 := by
      constructor
      · intro j
        by_cases hj : j ∈ S
        · simpa [pad,hj] using hl ⟨j,hj⟩
        simp [pad,hj]
      intro hh
      exact h (le_antisymm hl (fun i => by simpa using hh i.val))
    have hu : ∀ i, F.u g.x i < F.u 1 i :=
      fun i => div_lt_div_of_pos_right (mass_strict hp) (by positivity)
    apply (show F.gain t 1 ≤ F.gain t g.x from g.opt.2 hbox).not_gt
    exact gain_lt.mpr fun i => (F.gain_le t g.x i).trans_lt (sub_lt_sub_right (hu i) _)
  refine ⟨he,?_⟩
  rw [g.eq,he]
  let i := Classical.arbitrary S
  exact (F.gain_le t 1 i).trans (sub_nonpos.mpr ((mean ι).project_bound S (a := 1)
    ⟨zero_le_one,le_rfl⟩ i))

end PublicGoods.Economy.Transport

