import OnlineReachabilityPreservers.CoveFlat
import OnlineReachabilityPreservers.CoveFan

/-! Keep positions that have no large fan. No test on the number
of distinct landings, lengths of rows or their intersections. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cove
open Finset Detour HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p W M k b h r : ℕ} {rows src sel : Family n p}
open scoped Classical

noncomputable def thin (src : Family n p) (W k b : ℕ) : Family n p :=
  fun i => (src i).filter fun z => decide (¬ Fan src src W k b i z)

theorem thin_cover (ss : ∀ i, (src i).Nodup) (W k b : ℕ) :
    ∃ E S, Cover src (thin src W k b) W k b (b*(k-4)) E S (shade src W) := by
  let sel := thin src W k b
  have sub (i) : (sel i).Sublist (src i) := List.filter_sublist
  have masks (i : Fin p) (z : Fin n) :
      ∃ B : Finset (Fin p), ∃ T : Finset (Fin (n+1)), i ∉ B ∧ B.card ≤ b*(k-4) ∧
        T.card ≤ b ∧ (z ∈ sel i → Mask src sel W k i z B T) := by
    by_cases on : z ∈ sel i
    · have no : ¬ Fan src src W k b i z := of_decide_eq_true (List.mem_filter.mp on).2
      obtain ⟨B,T,off,size,few,cut⟩ := mask_of_no_fan no
      refine ⟨B,T,off,size,few,?_⟩
      rintro _ t a ⟨x,hx,y,hy,e,ret,d⟩
      exact cut t a ⟨x,(sub i).subset hx,y,(sub i).subset hy,e,ret,d⟩
    exact ⟨∅,∅,by simp,by simp,by simp,fun m => (on m).elim⟩
  choose E S off size few cut using masks
  exact ⟨E,S,cover_of_masks ss sub E S off size (fun i x _ => few i x) cut⟩

def fee (k b r : ℕ) := 8*(r * (3^b * (4*(b*(k-4)))))^2

theorem flat (ss : ∀ i, (src i).Nodup) (ok : HalfBridgeFree (Before src) k)
    (lo : 6 ≤ k) (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M) (pb : 0 < b)
    (share : M ≤ r * mass (thin src (M/p) k b)) : Flat n p k M (fee k b r) := by
  obtain ⟨_,_,c⟩ := thin_cover ss (M/p) k b
  obtain ⟨active,kept,back,sub,pay,apart⟩ := c.select ss (Nat.mul_pos pb (by omega))
  exact apart.flat (fun i => (back i).nodup (ss i))
    (localOrderAdmissible_of_sublist (half:=true) ss back ok) lo sub hp long
    ((sum_le_sum fun i _ => (back i).length_le).trans cap)
    (share.trans ((Nat.mul_le_mul_left r pay).trans_eq (mul_assoc ..).symm))

end OnlineReachabilityPreservers.Cove
