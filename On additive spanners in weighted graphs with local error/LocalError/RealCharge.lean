import LocalError.Exposure
namespace LocalError.Network.Family
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V}
  {T H : Finset (Sym2 V)} {g a : ℝ}

/-- Charge the whole purchased path against the rescaled potential,
at the original endpoints. The only seed needed is the comparator. -/
theorem chargePath (f : Family N) (ht : N.Connected T) (inc : T ⊆ H)
    (hg : 0 ≤ g) (ha : 0 ≤ a) (ha' : a ≤ 1) (z : V × V)
    (bad : ¬N.Good H z (4*a)) :
    let p := f.path z
    let J := H ∪ p.edges.toFinset
    3*N.volume H (N.mass T g) 4 (2*a) (N.peak p) + a*g*N.cost p ≤
    3*N.volume J (N.mass T g) 4 (2*a) (N.peak p) := by
  let p := f.path z
  let J := H ∪ p.edges.toFinset
  apply Lamp.sharper (β := 0) ht inc hg hg zero_le_one ha ha' (.inr ⟨rfl,rfl⟩)
    .nil p .nil (by simpa using f.short z) (by simp [Uses])
    (fun _ e => mem_union_right _ (List.mem_toFinset.mpr e)) (by simp [Uses])
    subset_union_left (peak_bound p).2 (peak_bound p).1
    ((peak_le p).trans (ht.bound _ (f.short z))) {z.1} {z.2}
    (by simpa using N.mass_ge T g z.1) (by simpa using N.mass_ge T g z.2)
  · intro x hx
    rw [mem_singleton.mp hx,zero_mul]
    exact Network.refl _
  · intro y hy
    rw [mem_singleton.mp hy,zero_mul]
    exact Network.refl _
  · simp only [cost_append,cost_nil,zero_add,add_zero,mul_zero]
    intro h
    exact bad (fun q hq => h.weaken (add_le_add (f.short z q)
      (mul_le_mul_of_nonneg_left (f.low z q hq) (by positivity))))

/-- The set of remaining ordered pairs decreases at each visit. The
proof charges each full purchased path, bounding the actual weight
increase even when paths overlap. -/
theorem account (f : Family N) (ht : N.Connected T) (hv : N.Valid T)
    (hg : 0 ≤ g) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ K, T ⊆ K ∧ N.Spans univ K (4*a) ∧
      a*g*(N.weight K - N.weight T) ≤ 15*(∑ x, N.mass T g x)^2 := by
  let μ := N.mass T g
  have hm (x : V) := hg.trans (N.mass_ge T g x)
  have aux (Q : Finset (V × V)) (H : Finset (Sym2 V)) (inc : T ⊆ H) (valid : N.Valid H)
      (done : ∀ y ∉ Q, N.Good H y (4*a))
      (w : ℝ) (low : ∀ y ∈ Q, w ≤ N.peak (f.path y)) :
      ∃ K, H ⊆ K ∧ N.Spans univ K (4*a) ∧
        a*g*(N.weight K - N.weight H) + 3*N.volume H μ 4 (2*a) w ≤ 15*(∑ x, μ x)^2 := by
    induction Q using Finset.strongInductionOn generalizing H w with
    | _ Q ih =>
      by_cases hn : Q.Nonempty
      · obtain ⟨z,hz,first,_⟩ := f.nextPair hn
        let p := f.path z
        let W := N.peak p
        have entry : ∃ J, H ⊆ J ∧ N.Valid J ∧ N.Good J z (4*a) ∧
            a*g*(N.weight J - N.weight H) + 3*N.volume H μ 4 (2*a) W ≤
            3*N.volume J μ 4 (2*a) W := by
          by_cases ok : N.Good H z (4*a)
          · exact ⟨H,Subset.rfl,valid,ok,by simp⟩
          let J := H ∪ p.edges.toFinset
          refine ⟨J,subset_union_left,
            valid.union (fun _ he => p.edges_subset_edgeSet (List.mem_toFinset.mp he)),?_,?_⟩
          · intro q _
            exact ⟨p,fun _ h => mem_union_right _ (List.mem_toFinset.mpr h),
              (f.short z q).trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
                (peak_bound q).1))⟩
          · have hw : N.weight J ≤ N.weight H + N.cost p :=
              (N.weight_union _ _).trans (add_le_add le_rfl (N.list_weight _).1)
            have h : N.weight J - N.weight H ≤ N.cost p := by linarith
            rw [add_comm]
            exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (mul_nonneg ha hg))).trans
              (f.chargePath ht inc hg ha ha' z ok)
        obtain ⟨J,sub,vj,ok,pay⟩ := entry
        have more : ∀ y ∉ Q.erase z, N.Good J y (4*a) := by
          intro y hy
          by_cases h : y = z
          · exact h.symm ▸ ok
          exact (done y (fun hit => hy (mem_erase.mpr ⟨h,hit⟩))).mono sub
        obtain ⟨K,jk,sp,bill⟩ := ih _ (erase_ssubset hz) J (inc.trans sub) vj more W
          (fun y hy => first y (mem_of_mem_erase hy))
        refine ⟨K,sub.trans jk,sp,?_⟩
        have hvol : N.volume H μ 4 (2*a) w ≤ N.volume H μ 4 (2*a) W :=
          N.volume_mono (Subset.refl H) hm _ (by positivity) (low z hz)
        linarith only [bill,pay,hvol]
      · refine ⟨H,Subset.rfl,⟨valid,fun y _ => done y (fun hy => hn ⟨y,hy⟩)⟩,?_⟩
        have h := N.volume_bound H hm 4 (2*a) w
        norm_num at h
        linarith
  obtain ⟨K,inc,sp,bill⟩ := aux univ T Subset.rfl hv (by simp) 0 (fun y _ => (peak_bound _).1)
  refine ⟨K,inc,sp,?_⟩
  change a*g*(N.weight K - N.weight T) ≤ 15*(∑ x, μ x)^2
  linarith only [bill, N.volume_nn T hm 4 (2*a) 0]
end LocalError.Network.Family
