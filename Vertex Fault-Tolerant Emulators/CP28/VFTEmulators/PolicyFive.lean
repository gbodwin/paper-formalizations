import VFTEmulators.PolicyBinary
import VFTEmulators.PolicyOriginal
namespace VFTEmulators.Policy
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d f : ℕ}

local notation "N" => Fintype.card V
theorem online_five (Y : Live.Input V) (hf : 0 < f) (hn : 0 < N) :
    let b := depth N f
    let Ω := Bits V b
    let out := fun z : Ω => (launch Y f z).1.2
    N*(4*f) ≤ param N f ^ 3 ∧ param N f ^ 3 < 32*N*f ∧
    Fintype.card (Key V × Fin (b*2)) ≤ N^4*(N*(4*f)*2) ∧
    (∀ z : Ω, (launch Y f z).2 ≤ scanBound N (N*(4*f)) ∧
      Emulator Y.G (out z) (undirected Y.W) f 5) ∧
    ∃ E : Finset Ω, (N+1)^7*E.card ≤ Fintype.card Ω ∧
      ∀ z ∉ E, (out z).card ≤ Input.cap N (4*f) (param N f) := by
  intro b Ω out
  have size := cube_range hf hn
  have pp : 0 < 2^b := by positivity
  have eq : (fast Y).protect (4*f) = f := Nat.mul_div_cancel_left _ (by decide)
  obtain ⟨E,rare,safe,small⟩ := (fast Y).algorithm1_size (4*f) (by positivity) hn pp size.1
  have ok (z : Ω) := realizes Y f (encode V b z) b
  refine ⟨size.1,size.2,(bit_count V b).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 (depth_bound ..))),?_,
    E.image (encode V b).symm,?_,?_⟩
  · intro z
    refine ⟨(ok z).2.trans (time_bound ..),?_⟩
    have good := safe (encode V b z)
    rw [eq] at good
    change Emulator Y.G (machine Y f (encode V b z) b).1.2 (undirected Y.W) f 5
    rw [(ok z).1]
    exact good
  · rw [card_image_of_injective _ (encode V b).symm.injective,Fintype.card_congr (encode V b)]
    exact rare
  intro z hz
  change (machine Y f (encode V b z) b).1.2.card ≤ _
  rw [(ok z).1]
  exact small _ (fun m => hz (mem_image.mpr ⟨_,m,Equiv.symm_apply_apply ..⟩))

end
end VFTEmulators.Policy
