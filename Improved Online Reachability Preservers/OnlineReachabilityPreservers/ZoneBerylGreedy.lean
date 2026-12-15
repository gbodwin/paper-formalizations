import OnlineReachabilityPreservers.ZoneBerylInsert

/-! Greedy construction on any candidate set. Every rejection is witnessed against the final retained family. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beryl
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open Crest
variable {S T : Finset (Cell n p)}

theorem Reject.extend (r : Reject rows (view rows S) h i y x)
    (ss : ∀ i, (rows i).Nodup) (sub : S ⊆ T) :
    Reject rows (view rows T) h i y x := by
  obtain ⟨first,step,l,ret,nd,size,e⟩ := r
  exact ⟨(view_mono rows sub i).subset first,step,l,
    ret.lift (fun j => (view_sub rows T j).nodup (ss j)) (view_mono rows sub),nd,size,e⟩

theorem greedy (ss : ∀ i, (rows i).Nodup) (h : ℕ) (A : Finset (Cell n p)) :
    ∃ S ⊆ A, Core rows (view rows S) h ∧
      ∀ v ∈ A \ S, ∃ x, Reject rows (view rows S) h v.1 v.2 x := by
  classical
  refine Finset.strongInductionOn A ?_
  intro A ih
  by_cases hit : A.Nonempty
  · obtain ⟨⟨i,y⟩,m,top⟩ := exists_max_image A (rank rows) hit
    obtain ⟨U,sub,c,drop⟩ := ih _ (erase_ssubset m)
    have inc := sub.trans (erase_subset _ _)
    by_cases ok : NoCycle (view rows (insert (i,y) U)) h
    · refine ⟨_,insert_subset m inc,⟨ss,view_sub rows _,ok⟩,?_⟩
      intro v mv
      obtain ⟨on,out⟩ := mem_sdiff.mp mv
      simp only [mem_insert,not_or] at out
      obtain ⟨x,r⟩ := drop v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨out.1,on⟩,out.2⟩)
      exact ⟨x,r.extend ss (subset_insert ..)⟩
    refine ⟨U,inc,c,?_⟩
    intro v mv
    obtain ⟨on,out⟩ := mem_sdiff.mp mv
    by_cases eq : v = (i,y)
    · subst v
      exact add_last c (fun z a => top z ((insert_subset m inc) a)) ok
    exact drop v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨eq,on⟩,out⟩)
  rw [not_nonempty_iff_eq_empty.mp hit]
  refine ⟨∅,subset_refl _,⟨ss,view_sub rows _,?_⟩,by simp⟩
  intro i x y l xy
  exact absurd (member.mp xy.1).2 (notMem_empty _)

end OnlineReachabilityPreservers.Detour.Beryl
