import Estimator
namespace Certified
open Notes Sketch Finset
variable {n : ℕ}

/-- At saturation singleton cells already satisfy the size and accuracy constraints. -/
def limited (n j : ℕ) := if n ≤ 4^j then 0 else demand 1 j

def singletons (n : ℕ) : Parts (V n) := univ.image fun x => {x}

theorem singletons_spec (n : ℕ) :
    Partition (singletons n) ∧ (singletons n).card ≤ n := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,card_image_le.trans (by simp [V])⟩
  · intro U hu W hw ne
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp hw
    exact disjoint_left.mpr fun z hx hy =>
      ne (by rw [← mem_singleton.mp hx,← mem_singleton.mp hy])
  · intro U h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact singleton_nonempty x
  · exact fun x => ⟨{x},mem_image_of_mem _ (mem_univ x),mem_singleton_self _⟩

theorem singletons_blocks (A : R n n) :
    ∃ c, OnBlocks A (singletons n) c := by
  refine ⟨fun p => ∑ x ∈ p.1, ∑ y ∈ p.2, A x y,?_⟩
  intro U hu W hw x hx y hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hu
  obtain ⟨b,_,rfl⟩ := mem_image.mp hw
  simp [mem_singleton.mp hx,mem_singleton.mp hy]

theorem singletons_total (A : R n n) : total A (singletons n) ≤ 0 := by
  obtain ⟨c,hc⟩ := singletons_blocks A
  apply le_trans (lemma8 A A (singletons_spec n).1.1.1 hc)
  rw [sub_self]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  refine csSup_le ⟨_,Geometry.zero_mem _ _ _ _⟩ ?_
  rintro _ ⟨M,_,h,rfl⟩
  rw [Geometry.zero_left] at h
  exact le_of_eq (by rw [Geometry.size,← h,Real.sqrt_zero])

theorem limited_le (n i : ℕ) : steps (limited n) i ≤ steps (demand 1) i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [steps,steps]
    apply Nat.add_le_add ih
    unfold limited
    split
    · exact Nat.zero_le _
    · exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 1
        (Nat.pow_le_pow_right (by decide : 0 < 4) ih)) _

def denseGraph (E : EdgeList n) (e : ℚ) : Parts (V n) :=
  let t := traceSolve (matrix E) e (limited n)
  if n ≤ 4^(steps (limited n) t.1.index) then singletons n else cells t.2

theorem densePositive (E : EdgeList n) [NeZero n] {e : ℚ} (he : 0 < e) :
    let P := denseGraph E e
    Partition P ∧ P.card ≤ tower (4 * rounds e) ∧
    total (adj (graph E)) P < (e:ℝ) * (n:ℝ)^2 := by
  let f := limited n
  let t := traceSolve (matrix E) e f
  obtain ⟨ht,hc⟩ := trace_spec (matrix E) e f
  obtain ⟨hj,_,hr,_⟩ := strong (matrix E) he f
  rw [← ht] at hj hr
  let j := steps f t.1.index
  have hb : 4^j ≤ tower (4 * rounds e) := by
    apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 4)
      (hj.trans (limited_le n _)))
    simpa using tower_steps (m := 1) (a := 0) le_rfl (rounds e)
  have ep : 0 < (e:ℝ) := by exact_mod_cast he
  simp only [denseGraph]
  split
  · next h =>
    have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    exact ⟨(singletons_spec _).1,(singletons_spec n).2.trans (h.trans hb),
      lt_of_le_of_lt (singletons_total _) (by positivity)⟩
  · next h =>
    have hsize : (cells t.2).card ≤ 4^j :=
      (cells_card _).trans (Nat.pow_le_pow_right (by decide : 0 < 4) hc.1)
    have hd : (cells t.2).card^2 ≤ f j := by
      rw [show f j = demand 1 j from ite_eq_right h,demand,one_mul]
      exact Nat.pow_le_pow_left hsize _
    rw [embed_matrix] at hr
    refine ⟨cells_partition _,hsize.trans hb,?_⟩
    simpa only [V,Fintype.card_fin] using discrepancy_bound (graph E)
      (cells_partition _).1.1 (constant hc) ep hd hr

theorem graph9 (E : EdgeList n) {e : ℚ} (he : 0 < e) :
    let P := denseGraph E e
    Partition P ∧ P.card ≤ tower (4 * rounds e) ∧
    total (adj (graph E)) P ≤ (e:ℝ) * (n:ℝ)^2 := by
  by_cases hn : n = 0
  · subst n
    have h : denseGraph E e = singletons 0 := by simp [denseGraph]
    rw [h]
    exact ⟨(singletons_spec _).1,(singletons_spec 0).2.trans (Nat.zero_le _),
      (singletons_total _).trans (by simp)⟩
  · let : NeZero n := ⟨hn⟩
    obtain ⟨hp,hc,hd⟩ := densePositive E he
    exact ⟨hp,hc,hd.le⟩

theorem graph10 (E : EdgeList n) [NeZero n] {e : ℚ} (he : 0 < e) :
    let P := denseGraph E (e^2)
    Partition P ∧ P.card ≤ tower (4 * rounds ((e:ℝ)^2)) ∧
    (∑ p ∈ irregular (adj (graph E)) P (e:ℝ), area p) < (e:ℝ) * (n:ℝ)^2 := by
  obtain ⟨hp,hc,hd⟩ := densePositive E (sq_pos_of_pos he)
  rw [Rat.cast_pow] at hc hd
  have ep : 0 < (e:ℝ) := by exact_mod_cast he
  refine ⟨hp,hc,lt_of_mul_lt_mul_left ?_ ep.le⟩
  rw [← mul_assoc,← sq]
  exact lt_of_le_of_lt (mass _ _ _) hd
end Certified
