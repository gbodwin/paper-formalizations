import PartialEFT.RightPanel
namespace PartialEFT.Suzuki.Return
open Wilson MulAction Incidence
open scoped Pointwise
variable {K : Type} [Field K]

def reprPoint : Option K → Space K
  | none => unit K 0
  | some x => x • unit K 0 + unit K 1

def project (z : Space K) : Set (Space K) := {v | ∃ s : K, v = s • z}

def pointSet (x : Option K) := project (reprPoint x)

theorem point_inj : Function.Injective (pointSet (K := K)) := by
  intro x y e
  have a : reprPoint x ∈ pointSet x := ⟨1,(one_smul _ _).symm⟩
  rw [e] at a
  obtain ⟨s,h⟩ := a
  have b := congrFun h 0
  have c := congrFun h 1
  cases x <;> cases y <;> simp [reprPoint,unit] at b c ⊢ <;> grind

theorem point_none : pointSet (none : Option K) = axes K 1 := by
  ext z
  constructor
  · rintro ⟨s,rfl⟩ j hj
    simp [reprPoint,unit,show j.val ≠ 0 by omega]
  · intro h; exact ⟨_,axis0 h⟩

theorem normalized {z : Space K} (hz : z ∈ axes K 2) (ne : z ≠ 0) :
    ∃ x : Option K, project z = pointSet x := by
  have e := decomposition hz
  have r : ∃ x : Option K, ∃ s : K, s ≠ 0 ∧ z = s • reprPoint x := by
    by_cases b : z 1=0
    · rw [b,zero_smul,add_zero] at e
      exact ⟨none,z 0,fun q => ne (by rw [e,q,zero_smul]),e⟩
    · refine ⟨some (z 0/z 1),z 1,b,?_⟩
      rw [reprPoint,smul_add,← mul_smul,mul_div_cancel₀ _ b]
      exact e
  obtain ⟨x,s,ns,h⟩ := r
  refine ⟨x,?_⟩
  ext y
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u*s,by rw [h,mul_smul]⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u/s,by rw [h,← mul_smul,div_mul_cancel₀ _ ns]⟩

theorem column_one : ∀ j : Fin 26,
    (sigma j.val).filter (fun s => s%26 == 0) = (if j.val=1 then [0] else []) ∧
    (long j.val).filter (fun s => s%26 == 1) = (if j.val≤1 then [1] else []) := by
  decide +kernel

theorem swapped : move sigma (unit K 0) = unit K 1 := by
  funext j
  change total (atSlot (unit K 0)) (sigma j.val) = _
  rw [← trim _ (fun s => s%26 == 0) _ (by intro t ht; simp [atSlot,slot,unit,beq_eq_false_iff_ne.mp ht]),
    (column_one j).1]
  split <;> simp_all [total,atSlot,unit,slot]

theorem long_one : move long (unit K 1) = reprPoint (some 1) := by
  funext j
  change total (atSlot (unit K 1)) (long j.val) = _
  rw [← trim _ (fun s => s%26 == 1) _ (by intro t ht; simp [atSlot,slot,unit,beq_eq_false_iff_ne.mp ht]),
    (column_one j).2]
  split
  · rename_i h
    rcases (show j.val=0 ∨ j.val=1 by omega) with b|b <;> simp [total,atSlot,reprPoint,unit,slot,b]
  · rename_i h
    simp [total,reprPoint,unit,show j.val≠0 by omega,show j.val≠1 by omega]

variable (T : Twist K)
theorem diag_one (a : K) (ha : a ≠ 0) :
    diagonal T a 1 (a^2*T.aut a)⁻¹ (reprPoint (some 1)) = reprPoint (some a) := by
  have nz : T.aut a ≠ 0 := by simpa using ha
  funext j
  by_cases b : j.val=0
  · simp only [reprPoint,diagonal,unit,b,ite_true,one_smul,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,show weight 0 = ⟨3,1,2,1⟩ by rfl,character,map_one]
    simp
    field_simp
  by_cases c : j.val=1
  · simp only [reprPoint,diagonal,unit,c,ite_true,one_smul,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,show weight 1 = ⟨2,1,3,1⟩ by rfl,character,map_one]
    simp
    field_simp
  simp [diagonal,reprPoint,unit,b,c]

variable [CharP K 2] [Finite K]
theorem image_one (g : ambient T) : g • axes K 1 = project (g • unit K 0) := by
  obtain ⟨r,e⟩ := realization T g
  ext z
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x 0,by rw [e,e,axis0 hx,word_scalar]; simp [unit]⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t • unit K 0,fun j hj => by simp [unit,show j.val ≠ 0 by omega],
      by rw [e,e,word_scalar]⟩

theorem classify (g : ambient T) (hg : g • axes K 2 = axes K 2) :
    ∃ x : Option K, g • axes K 1 = pointSet x := by
  have h : unit K 0 ∈ axes K 2 := fun j hj => ite_eq_right (by omega)
  have hz : g • unit K 0 ∈ axes K 2 := hg ▸ Set.smul_mem_smul_set h
  obtain ⟨r,e⟩ := realization T g
  have zero : g • (0 : Space K) = 0 := by simpa [e] using word_scalar T r 0 (unit K 0)
  rw [image_one]
  apply normalized hz
  intro a
  have b := congrFun (MulAction.injective g (a.trans zero.symm)) 0
  simp [unit] at b

theorem produce (x : K) : ∃ u : ambient T, Positive K false u ∧
    pointSet (some x) = u • reflect T false • axes K 1 := by
  by_cases h : x=0
  · refine ⟨1,.one,?_⟩
    rw [one_smul,image_one]
    change pointSet (some x) = project (move sigma _)
    rw [swapped,h]
    simp [pointSet,reprPoint]
  have nz : T.aut x ≠ 0 := by simpa using h
  have nt := inv_ne_zero (mul_ne_zero (pow_ne_zero 2 h) nz)
  let d : Generator K := .D _ _ _ h one_ne_zero nt
  have p : Positive K false (op T .L) := by simpa using Positive.append Positive.one (long_sparse T)
  refine ⟨op T d * op T .L,push T p (diag_sparse T false _ _ _),?_⟩
  rw [← mul_smul,image_one,mul_smul,mul_smul]
  change pointSet (some x) = project (diagonal T x 1 (x^2*T.aut x)⁻¹
    (move long (move sigma (unit K 0))))
  rw [swapped,long_one,diag_one T x h]
  rfl

theorem left_factor (g : ambient T) (hg : g • axes K 2 = axes K 2) :
    g • axes K 1 = axes K 1 ∨
    ∃ u : ambient T, Positive K false u ∧ g • axes K 1 = u • reflect T false • axes K 1 := by
  obtain ⟨x,e⟩ := classify T g hg
  rw [e]
  cases x with
  | none => exact .inl point_none
  | some x => exact .inr (produce T x)
end PartialEFT.Suzuki.Return
