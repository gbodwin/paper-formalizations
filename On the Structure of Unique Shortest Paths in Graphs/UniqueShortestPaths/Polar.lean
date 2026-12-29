import UniqueShortestPaths.Chambers

/-! Continuous polar coordinates, using half-open sectors for uniqueness. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Function Set Metric
open scoped Classical unitInterval
variable {F : Type*}

abbrev Disk := ↥(closedBall (0 : ℂ) 1)
abbrev OpenDisk := ↥(ball (0 : ℂ) 1)
namespace Polar
variable {n : ℕ} [NeZero n]
def advance (k : Fin n) : Fin n :=
  if h : k.val + 1 < n then ⟨k.val + 1,h⟩ else 0
theorem npos (n : ℕ) [NeZero n] : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

def phase (k : Fin n) (u : I) :=
  AddCircle.homeomorphCircle (npos n).ne' ((k.val : ℝ) + u.val)

@[fun_prop] theorem phase_cont (k : Fin n) : Continuous (phase k) :=
  (AddCircle.homeomorphCircle _).continuous.comp
    ((AddCircle.continuous_mk' _).comp (continuous_const.add continuous_subtype_val))

theorem phase_next (k : Fin n) : phase k 1 = phase (advance k) 0 := by
  unfold advance phase
  split
  · simp
  next h =>
    have e : (k.val : ℝ) + 1 = n := by exact_mod_cast (show k.val+1 = n by omega)
    apply congrArg
    change (((k.val : ℝ)+1 : ℝ) : AddCircle (n : ℝ)) = (((0 : ℕ) : ℝ)+0 : ℝ)
    rw [e,AddCircle.coe_period]
    simp

theorem phase_unique {k l : Fin n} {u v : I} (hu : u.val < 1) (hv : v.val < 1)
    (h : phase k u = phase l v) : k = l ∧ u = v := by
  have : Fact (0 < (n : ℝ)) := ⟨npos n⟩
  have mem (i : Fin n) (z : I) (hz : z.val < 1) :
      (i.val : ℝ) + z.val ∈ Ico 0 (0 + (n : ℝ)) := by
    have he : (i.val : ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    exact ⟨add_nonneg (Nat.cast_nonneg _) z.property.1,by linarith⟩
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (mem k u hu) (mem l v hv)).mp
    ((AddCircle.homeomorphCircle (npos n).ne').injective h)
  have hk : k = l := by
    apply Fin.ext
    rcases lt_trichotomy k.val l.val with hs|hs|hs
    · have hh : (k.val : ℝ)+1 ≤ l.val := by exact_mod_cast hs
      linarith [v.property.1]
    · exact hs
    have hh : (l.val : ℝ)+1 ≤ k.val := by exact_mod_cast hs
    linarith [u.property.1]
  subst l
  exact ⟨rfl,Subtype.ext (add_left_cancel he)⟩

theorem phase_full (z : Circle) : ∃ (k : Fin n) (u : I), u.val < 1 ∧ phase k u = z := by
  have : Fact (0 < (n : ℝ)) := ⟨npos n⟩
  let y := (AddCircle.homeomorphCircle (npos n).ne').symm z
  let x := AddCircle.equivIco (n : ℝ) 0 y
  have hn : x.val < (n : ℝ) := by simpa using x.property.2
  let i := ⌊x.val⌋₊
  have hi : (i : ℝ) ≤ x.val := Nat.floor_le x.property.1
  have ht : x.val - i < 1 := by linarith [show x.val < (i : ℝ)+1 from Nat.lt_floor_add_one _]
  refine ⟨⟨i,by exact_mod_cast hi.trans_lt hn⟩,⟨x.val-i,sub_nonneg.mpr hi,ht.le⟩,ht,?_⟩
  change AddCircle.homeomorphCircle (npos n).ne' (((i : ℝ)+(x.val-(i : ℝ)) : ℝ) : AddCircle (n : ℝ)) = z
  rw [add_sub_cancel,show (x.val : AddCircle (n : ℝ)) = y from AddCircle.coe_equivIco]
  exact (AddCircle.homeomorphCircle _).apply_symm_apply _

def loc (k : Fin n) (r u : I) : Disk :=
  ⟨(r.val : ℂ) * (phase k u).val,by
    simpa [mem_closedBall,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r.property.1]
      using r.property.2⟩

theorem radius (k : Fin n) (r u : I) : ‖(loc k r u).val‖ = r.val := by
  simp [loc,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r.property.1]
theorem loc_next (k : Fin n) (r : I) : loc k r 1 = loc (advance k) r 0 := by
  simp [loc,phase_next]

theorem equal {k l : Fin n} {r t u v : I} (hu : u.val < 1) (hv : v.val < 1)
    (he : loc k r u = loc l t v) : r = t ∧ (r.val = 0 ∨ (k = l ∧ u = v)) := by
  have hr : r = t := Subtype.ext (by rw [← radius k r u, he, radius])
  subst t
  refine ⟨rfl,?_⟩
  by_cases h : r.val = 0
  · exact .inl h
  exact .inr (phase_unique hu hv (Subtype.ext
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h) (congrArg Subtype.val he))))

theorem full (z : Disk) :
    ∃ (k : Fin n) (r u : I), u.val < 1 ∧ loc k r u = z := by
  let r : I := ⟨‖z.val‖,norm_nonneg _,by simpa only [mem_closedBall,dist_zero_right] using z.property⟩
  by_cases h : z.val = 0
  · exact ⟨0,0,0,zero_lt_one,Subtype.ext (by simp [loc,h])⟩
  have hn : (‖z.val‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
  let p : Circle := ⟨z.val / ‖z.val‖,by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]⟩
  obtain ⟨k,u,hu,he⟩ := phase_full (n := n) p
  exact ⟨k,r,u,hu,Subtype.ext (by
    change (‖z.val‖ : ℂ) * (phase k u).val = z.val
    rw [he]
    exact mul_div_cancel₀ _ hn)⟩

def disk (n : ℕ) [NeZero n] : C(Fin n × I × I, Disk) :=
  ⟨fun x => loc x.1 x.2.1 x.2.2,continuous_prod_of_discrete_left.mpr fun k => by
    simp only [loc]
    fun_prop⟩

theorem quotient (n : ℕ) [NeZero n] : IsQuotientMap (disk n) := by
  apply IsQuotientMap.of_surjective_continuous _ (disk n).continuous
  intro z
  obtain ⟨k,r,u,_,h⟩ := full (n := n) z
  exact ⟨(k,r,u),h⟩

end Polar
end UniqueShortestPaths.Surface
