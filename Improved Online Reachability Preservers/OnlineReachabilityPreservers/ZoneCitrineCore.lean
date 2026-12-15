import OnlineReachabilityPreservers.ZoneCitrineExits

/-! Two reserves and one tail cut leave a large family with a uniform bound on the number of long returns. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Citrine
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open scoped Classical

noncomputable def bad (core : Fin p → List (Fin n)) (h L : ℕ) :=
  (univ : Finset (Fin p × Fin n)).filter fun t => Ledger.Long core h L t.1 t.2

theorem core_exists (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (D L : ℕ) :
    ∃ core : Fin p → List (Fin n), (∀ i, (core i).Sublist (rows i)) ∧
      (bad core h L).card * L * D * L * D ≤ n*p ∧
      3969 * (∑ i, (rows i).length) ≤ 4096 * (∑ i, (core i).length) +
        520192 * (n*(D+3)) + 4032 * (p*L) := by
  obtain ⟨C,mid,one,first⟩ := clip ss (D+3)
  have part (i) := (initial_sub mid L i).trans (one.sub i)
  obtain ⟨B,core,two,second⟩ := clip (fun i => (part i).nodup (ss i)) (D+3)
  have sub (i) := (two.sub i).trans (part i)
  have loss : (∑ i, (mid i).length) ≤ (∑ i, (initial mid L i).length) + p*L := by
    have lower (i) : (mid i).length ≤ (initial mid L i).length + L := by
      simp only [initial,List.length_take]
      omega
    simpa [sum_add_distrib] using sum_le_sum (s := univ) fun i _ => lower i
  refine ⟨core,sub,count ss sub free (exits ss free one two) _ (fun t m => (mem_filter.mp m).2),?_⟩
  omega

end OnlineReachabilityPreservers.Detour.Citrine
