import Freeze.Values
noncomputable section
namespace PolynomialVFT.Freeze.Stars
open SimpleGraph Finset VFTSpanners
attribute [local instance] Classical.propDecidable
variable {r : ℕ} {A h : ℝ}

def probe (p : Fin r × Fin r) := s(leaf false p.1,leaf true p.2)
def jobs (r : ℕ) : Labels (V r) := univ.image probe
def priceQ (A : ℝ) (r : ℕ) := 2*A+r+1/3

theorem probes (r : ℕ) : (jobs r).card = r^2 := by
  have inj : Function.Injective (probe (r:=r)) := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ he
    simpa [probe,Sym2.eq_iff,leaf,endpt] using he
  rw [jobs,card_image_of_injective _ inj]
  simp [sq]

theorem ask {e : Sym2 (V r)} (he : e ∈ jobs r) :
    ¬e.IsDiag ∧ cost A h e = priceQ A r := by
  obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp he
  exact ⟨by simp [probe,leaf,endpt],rfl⟩

theorem spanned (a : Scale r A h) {e : Sym2 (V r)} (he : e ∈ jobs r) :
    ¬test (cost A h) 3 (stage r) e := by
  obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp he
  have xr := x.isLt
  let i : Fin r := ⟨r-1,by omega⟩
  have hi : i.val+1 = r := by dsimp [i];omega
  have ht := route a i x y
  rw [hi] at ht
  obtain ⟨p,hp⟩ := ht.1
  intro ht'
  apply ht'
  refine ⟨_,_,rfl,p,fun _ _ => mem_univ _,?_⟩
  rw [hp]
  change value A h i ≤ (↑(3:ℕ):ℝ)*priceQ A r
  have he : (i.val:ℝ)+1 = r := by exact_mod_cast hi
  norm_num [value,total,priceQ]
  linarith [a.low]

theorem full (a : Scale r A h) :
    let l := (jobs r).toList ++ stream r A h r
    valid A h l ∧ run (test (cost A h) 3) l = stage r := by
  have ht := trajectory a r le_rfl
  obtain ⟨⟨hd,hs,hn⟩,he,hr⟩ := ht
  have cheap : ∀ e ∈ stream r A h r, cost A h e < priceQ A r := by
    intro e hem
    have hh : e ∈ stage r := he ▸ List.mem_toFinset.mpr hem
    rcases mem.mp hh with ⟨s,p,rfl⟩|⟨i,_,rfl⟩
    · rw [ray]
      unfold priceQ
      linarith [(span a p).2,Nat.cast_nonneg (α:=ℝ) r]
    rw [cross]
    unfold wire priceQ
    linarith [lt i]
  have hp : ∀ e ∈ (jobs r).toList, ¬e.IsDiag ∧ cost A h e = priceQ A r :=
    fun _ h => ask (mem_toList.mp h)
  constructor
  · refine ⟨List.nodup_append.mpr ⟨nodup_toList _,hd,?_⟩,
      List.pairwise_append.mpr ⟨?_,hs,?_⟩,?_⟩
    · intro e he d hd hed
      subst d
      exact (cheap _ hd).ne (hp _ he).2
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj _
      exact le_of_eq ((hp _ (List.getElem_mem hj)).2.trans
        (hp _ (List.getElem_mem hi)).2.symm)
    · intro e he d hd
      exact (cheap _ hd).le.trans_eq (hp _ he).2.symm
    intro e h
    rcases List.mem_append.mp h with h|h
    · exact (hp _ h).1
    exact hn e h
  suffices ∀ q : List (Sym2 (V r)), (∀ e ∈ q, e ∈ jobs r) →
      run (test (cost A h) 3) (q ++ stream r A h r) = stage r from
    this _ (fun _ hh => mem_toList.mp hh)
  intro q
  induction q with
  | nil => exact fun _ => hr
  | cons e q ih =>
    intro hh
    rw [List.cons_append,run,ih (fun d hd => hh d (by simp [hd])),
      ite_eq_right (spanned a (hh _ List.mem_cons_self))]

/-- In the long-leaf instance every pending probe has a strict violation
until the last bridge, which meets all thresholds at equality. -/
theorem critical (a : Scale r A A) (i x y : Fin r) :
    value A A i = 3*cost A A (probe (x,y)) + (r - (i.val+1) : ℕ) ∧
    (test (cost A A) 3 (table r A A (i.val+1)) (probe (x,y)) ↔ i.val+1 < r) := by
  have hq : cost A A (probe (x,y)) = priceQ A r := rfl
  have he : value A A i = 3*cost A A (probe (x,y)) + (r - (i.val+1) : ℕ) := by
    rw [hq,Nat.cast_sub i.isLt]
    simp only [value,total,priceQ,Nat.cast_succ]
    ring
  refine ⟨he,?_⟩
  by_cases hi : i.val+1 < r
  · refine iff_of_true ?_ hi
    have hd := (exactTable a i x y).distance
    unfold test probe
    rw [miss_iff _ (fun e => (positive a e).le),show (univ \ univ : Finset (V r)) = ∅ by simp,hd]
    apply (ENNReal.ofReal_lt_ofReal_iff (by
      rw [he];have := positive a (probe (x,y));positivity)).mpr
    rw [he]
    norm_num [probe]
    exact_mod_cast hi
  apply iff_of_false _ hi
  have hh : i.val+1 = r := by omega
  rw [table,hh,(trajectory a _ le_rfl).2.2]
  exact spanned a (mem_image.mpr ⟨_,mem_univ (x,y),rfl⟩)

end PolynomialVFT.Freeze.Stars
