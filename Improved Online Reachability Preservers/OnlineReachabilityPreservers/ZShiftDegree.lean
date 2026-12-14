import OnlineReachabilityPreservers.ZShiftCopy

/-! The degree split need preserve only the final cutoff. Its
projection back to the quiet positions is enough for path splitting. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShiftWidth
open Finset Comparison RowBand FixedReturn TerminalCut
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k L C : ℕ} {rows paths : Family n p} {T : Fin p → Finset (Fin n)}

theorem degree (ss : ∀ i, (rows i).Nodup)
    (part : ∀ i, (paths i).Sublist (rows i)) (incl : ∀ i x, x ∈ paths i → x ∈ T i)
    (hp : 0 < p) (long : p ≤ M) (cap : mass paths ≤ M) (pay : M ≤ C * mass paths)
    (deg : UpperDegree paths k L) (safe : Quiet rows (M/p/2+1) (k-4) T) :
    Clean n p k M (charge 4 (8*(C*L*2)^2)) := by
  obtain ⟨size,A,copy,fit,sub,nd,ok,one,bound,keep⟩ := deg
  let e := Fintype.equivFin A
  let out i := (copy i).map e
  let f := fun z => (e.symm z).val.fst
  have simple (i) : (out i).Nodup := (nd i).map e.injective
  have legal : HalfBridgeFree (Before out) k :=
    localOrderAdmissible_map_vertex_embedding (half := true) (k := k) copy nd e.toEmbedding ok
  have inside (i) : ((out i).map f).Sublist (paths i) := by
    simpa [out,f,List.map_map,Function.comp_def] using sub i
  have here {i z} (m : z ∈ out i) : e.symm z ∈ copy i := by
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp m
    simpa
  have unique : HalfCrossing.Unique out :=
    fun _ _ _ _ ne a b c d => e.symm.injective (one ne (here a) (here b) (here c) (here d))
  refine copied ss out f (fun i => (inside i).trans (part i))
    (fun i z m => incl i _ ((inside i).subset (List.mem_map_of_mem m)))
    simple legal unique hp long (by simpa using fit) ?_ ?_ ?_ safe
  · refine le_trans (sum_le_sum fun i _ => ?_) cap
    simpa using (inside i).length_le
  · rw [mul_assoc]
    exact pay.trans (Nat.mul_le_mul_left _ (by simpa [mass,out] using keep))
  intro z
  have same : occurrences (fun i => (out i).toFinset) z =
      occurrences (fun i => (copy i).toFinset) (e.symm z) := by
    ext i
    simp only [mem_occurrences,List.mem_toFinset]
    exact ⟨here,fun m => List.mem_map.mpr ⟨_,m,e.apply_symm_apply _⟩⟩
  rw [same]
  exact (bound _).trans (Nat.mul_le_mul_left _ cap)

end OnlineReachabilityPreservers.ShiftWidth
