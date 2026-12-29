import PathDiscrepancy.SelectedMass
import PathDiscrepancy.Lower

/-! The last inference on p. 30, retaining the square-root logarithm
from Theorem 5.1. Avoid changing the collection of designated paths. -/
namespace PathDiscrepancy.Grid.Dyadic
open Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {k b : ℕ}

theorem Induced.selected_max (d : Induced R k b) (hk : 32 ≤ k)
    (ext : LarsenTrace.{0,0}) :
    lowerWitness d.P d.K (fun i => (d.Q i).toFinset) (total k)
      ((1024*b)^2 * (24*(65+2))^4) := by
  obtain ⟨n,_,len,_,_,data,size,many,degree,scale⟩ := d.chosen
  have card : (nodes d.h.L d.h.m).card = total k := (count_nodes _ _).trans n
  have pos : 0 < total k := (Nat.two_pow_pos k).trans_le (logs hk).1
  have pp : 0 < d.P.card := (Nat.mul_pos pos (Nat.succ_pos k)).trans_le many
  obtain ⟨Y,sub,low⟩ := layered_five_one ext data k 65 (1024*b) size (by rw [card]; exact many)
    (by rw [card]; exact degree) (by rw [card]; exact scale) pp (by omega)
  refine ⟨Y.image d.loc,(image_mono _ sub).trans d.sub,?_⟩
  intro c
  obtain ⟨i,hi,hard⟩ := low (c ∘ d.loc)
  have eq : linearAnswer (Y.image d.loc) (d.Q i).toFinset c =
      linearAnswer Y (rows d.h.L d.h.j d.h.f i) (c ∘ d.loc) := by
    rw [linearAnswer,linearAnswer,sum_image (fun _ hx _ hy => d.draw.inj (sub hx) (sub hy))]
    refine sum_congr rfl (fun v hv => ?_)
    simp only [incidence,d.columns hi (sub hv),Function.comp_apply]
  exact ⟨i,hi,by rw [eq]; exact card.ge.trans hard⟩

end PathDiscrepancy.Grid.Dyadic
