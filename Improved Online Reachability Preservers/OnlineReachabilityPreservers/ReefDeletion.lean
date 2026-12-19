import OnlineReachabilityPreservers.ReefCapacity

/-! In a coloring where e has no answer we can add it back to
any safe subset after deleting e. This saves one unit of capacity. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Reef
open Finset Corner Quill
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p k q B d : ℕ} {rows : Family n p} {S T : Finset (Point n p)}
  {e : Point n p} {f : Palette n p q} {b : Bridge (Before rows) d}

variable [NeZero q]

theorem restore (sub : T ⊆ S) (he : e ∈ S) (ok : Safe rows k f T)
    (no : f ∉ good rows k q S e) : Safe rows k f (insert e T) := by
  intro c d lim b on
  let F := (insert e T).filter fun x => f.1 x.1 - f.2 x.2 = c
  have inc : F ⊆ S := (filter_subset _ _).trans (insert_subset he sub)
  by_cases use : Uses e b
  · exact no (visible (c := c) inc (fun _ m => (mem_filter.mp m).2) lim on use)
  apply ok c d lim b
  apply (erase_of_unused on use).mono
  intro x hx
  obtain ⟨ne,hx⟩ := mem_erase.mp hx
  obtain ⟨inT,col⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(mem_insert.mp inT).resolve_left ne,col⟩

theorem gain (he : e ∈ S) (f : Palette n p q) :
    capacity rows k (S.erase e) f + (if f ∈ (good rows k q S e)ᶜ then 1 else 0)
      ≤ capacity rows k S f := by
  obtain ⟨T,sub,ok,eq⟩ := best rows k (S.erase e) f
  have part := sub.trans (erase_subset _ _)
  rw [← eq]
  split
  · rename_i m
    have absent : e ∉ T := fun h => notMem_erase e S (sub h)
    rw [← card_insert_of_notMem absent]
    exact pay (insert_subset he part) (restore part he ok (mem_compl.mp m))
  · exact pay part ok

noncomputable def potential (rows : Family n p) (k q : ℕ) (S : Finset (Point n p)) :=
  ∑ f : Palette n p q, capacity rows k S f

theorem decrease (he : e ∈ S)
    (low : ¬ Fintype.card (Palette n p q) < 2*(good rows k q S e).card) :
    Fintype.card (Palette n p q) + 2*potential rows k q (S.erase e) ≤ 2*potential rows k q S := by
  have inc := sum_le_sum (s := univ) (fun f _ => gain (rows:=rows) (k:=k) he (q:=q) f)
  rw [sum_add_distrib,sum_boole] at inc
  simp only [filter_mem_eq_inter,univ_inter,Nat.cast_id] at inc
  have eq := card_compl_add_card (good rows k q S e)
  unfold potential
  omega

end OnlineReachabilityPreservers.Comparison.Reef
