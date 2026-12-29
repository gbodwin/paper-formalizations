import Directed.FairCells
noncomputable section
namespace Directed.Fair
open Finset Adaptive Witness
variable {V : Type} [Fintype V] [LinearOrder V]
    {u f : V → ℝ} {G : V → V → Prop} {a b : V}

def closed (U : Finset V) (u f : V → ℝ) (t : ℝ) :=
  U.filter fun x => f x ≤ t ∧ t ≤ f x+u x

/-- A distance above 1 may be represented by any number at least 1.
The equality covers every observable of the entire cut. -/
def ContinuousLevel (c : Levels u f) :=
  ∀ (U : Finset V) (r : V → ℝ), (∀ x, f x = min 1 (r x)) →
    ∀ F : Finset V → ℝ, Integral (fun t => F (closed U u r t)) 0 1
      (c.law.mean (fun t => F (hit U u f t)))

omit [Fintype V] [LinearOrder V] in
theorem identical (U : Finset V) (r : V → ℝ) (e : ∀ x, f x = min 1 (r x))
    {t z : ℝ} (lt : t < z) (hz : z < 1)
    (l : ∀ x, f x ≤ t ∨ z < f x)
    (h : ∀ x, min 1 (f x+u x) ≤ t ∨ z < min 1 (f x+u x)) :
    hit U u f t = closed U u r z := by
  ext x
  simp only [hit,closed,mem_filter]
  apply and_congr_right
  intro _
  by_cases hx : r x ≤ z
  · have eq := (e x).trans (min_eq_right (hx.trans hz.le))
    have hl : f x ≤ t := (l x).resolve_right (by rw [eq]; exact not_lt.mpr hx)
    rw [eq] at hl; simp only [hx,hl,true_and,eq]
    constructor
    · intro ht
      have hh := (h x).resolve_left (not_le.mpr (lt_min (lt.trans hz) (eq.symm ▸ ht)))
      rw [eq] at hh
      exact (lt_min_iff.mp hh).2.le
    · intro hh
      exact lt.trans_le hh
  · have he : t < f x := by rw [e]; exact lt_min (lt.trans hz) (lt.trans (lt_of_not_ge hx))
    simp [hx,he.not_ge]

omit [LinearOrder V] in
theorem level (hu : ∀ x, 0 ≤ u x) (hf : Label G u f a b)
    (ru : ∀ x, RatVal (u x)) (rf : ∀ x, RatVal (f x)) :
    ∃ c : Levels u f, ContinuousLevel c ∧ (∀ i, RatVal (c.law.wt i)) ∧
      Fintype.card c.law.I ≤ 2*Fintype.card V+3 := by
  let g x := min 1 (f x+u x)
  let S := insert 0 (insert 1 (univ.image f ∪ univ.image g))
  have hs : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · simp
    rcases mem_insert.mp h with rfl | h
    · simp
    rcases mem_union.mp h with h | h
    · obtain ⟨y,_,rfl⟩ := mem_image.mp h
      exact ⟨hf.lo y,hf.hi y⟩
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    exact ⟨le_min zero_le_one (add_nonneg (hf.lo _) (hu _)),min_le_left _ _⟩
  have rs : ∀ x ∈ S, RatVal x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact rat_zero
    rcases mem_insert.mp h with rfl | h
    · exact rat_one
    rcases mem_union.mp h with h | h
    · obtain ⟨y,_,rfl⟩ := mem_image.mp h
      exact rf _
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    unfold g
    rcases min_choice (1:ℝ) (f y+u y) with e|e <;> rw [e]
    · exact rat_one
    · exact (rf y).add (ru y)
  obtain ⟨T,μ,ht,hm,hp,hc,hq,hg⟩ := cells S 0 1 zero_le_one hs rat_zero rat_one rs
  let q : Law ℝ := ⟨↥T,fun i => μ i.val,Subtype.val,fun i => (ht _ i.property).2.2.le,
    by simpa [sum_attach] using hm⟩
  have mean (A : ℝ → ℝ) : q.mean A = ∑ t ∈ T, μ t*A t := by
    change (∑ i : ↥T, μ i.val*A i.val) = _
    rw [univ_eq_attach]; exact sum_attach T (fun t => μ t*A t)
  have ex : ∀ x y, x ∈ insert 0 (univ.image f ∪ univ.image g) →
    y ∈ insert 1 (univ.image f ∪ univ.image g) →
    q.mean (fun t => if x ≤ t ∧ t < y then 1 else 0) = max 0 (y-x) := by
    intro x y hx hy
    have sx : x ∈ S := by
      rcases mem_insert.mp hx with rfl | h
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_insert_of_mem h)
    have sy : y ∈ S := mem_insert_of_mem hy
    rw [mean]
    simp only [mul_ite,mul_one,mul_zero]
    rcases le_total x y with he | he
    · rw [max_eq_right (sub_nonneg.mpr he)]
      have eq := congrArg₂ (· - ·) (hp y sy) (hp x sx)
      rw [← sum_sub_distrib,sub_zero,sub_zero] at eq
      refine (sum_congr rfl ?_).trans eq
      intro t _
      split_ifs <;> simp
      all_goals grind
    · rw [max_eq_left (sub_nonpos.mpr he)]
      exact sum_eq_zero fun _ _ => ite_eq_right fun h => (h.2.trans_le he).not_ge h.1
  refine ⟨⟨q,fun i => ⟨(ht _ i.property).1,(ht _ i.property).2.1⟩,ex⟩,?_,
    fun i => hq _ i.property,?_⟩
  · intro U r e A
    change Integral _ 0 1 (q.mean (fun t => A (hit U u f t)))
    rw [mean]
    apply hg
    intro t z _ lt hz h
    apply congrArg A
    exact identical U r e lt hz
      (fun x => h _ (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem f (mem_univ x))))))
      (fun x => h _ (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem g (mem_univ x))))))
  · change Fintype.card ↥T ≤ _
    rw [Fintype.card_coe]
    have c1 := card_insert_le 0 (insert 1 (univ.image f ∪ univ.image g))
    have c2 := card_insert_le 1 (univ.image f ∪ univ.image g)
    have c3 := card_union_le (univ.image f) (univ.image g)
    have c4 : (univ.image f).card ≤ Fintype.card V := card_image_le.trans_eq card_univ
    have c5 : (univ.image g).card ≤ Fintype.card V := card_image_le.trans_eq card_univ
    unfold S at hc
    omega
end Directed.Fair
