import PathDiscrepancy.SixTen
import PathDiscrepancy.Normalized

/-! Section 8 on the actual paired systems of Lemma 6.10. The row
indices and the normalization are unchanged. -/
namespace PathDiscrepancy.Grid.Dyadic
open Ordered Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {k : ℕ}

variable {b : ℕ}

theorem Induced.columns (d : Induced R k b) {i : ℕ} (hi : i ∈ d.P)
    {v : Node} (hv : v ∈ nodes d.h.L d.h.m) :
    d.loc v ∈ (d.Q i).toFinset ↔ v ∈ rows d.h.L d.h.j d.h.f i := by
  obtain ⟨_,_,_,_,_,data,_⟩ := d.chosen
  obtain ⟨_,_,_,_,eq,_⟩ := d.paths i hi
  have a := d.draw.columns (p := walks d.h.L d.h.j d.h.f i) (data.inside i hi) hv
  rw [← eq,retain_toFinset,mem_inter,and_iff_right (mem_image_of_mem d.loc hv)] at a
  exact a

theorem Induced.selected_rms (d : Induced R k b) (hk : 32 ≤ k)
    (ext : RMS.LarsenSpectral.{0,0,_} R) :
    RMS.Lower d.P d.K (fun i => (d.Q i).toFinset) (total k)
      ((1024*b)^2 * (4608*(65+2)^2)^2) := by
  obtain ⟨n,_,len,_,_,data,size,many,degree,scale⟩ := d.chosen
  have card : (nodes d.h.L d.h.m).card = total k := (count_nodes _ _).trans n
  have pos : 0 < total k := (Nat.two_pow_pos k).trans_le (logs hk).1
  have pp : 0 < d.P.card := (Nat.mul_pos pos (Nat.succ_pos k)).trans_le many
  obtain ⟨_,Y,sub,low⟩ := RMS.layered ext data k 65 (1024*b) size (by rw [card]; exact many)
    (by rw [card]; exact degree) (by rw [card]; exact scale) pp (by omega)
  refine ⟨pp,Y.image d.loc,(image_mono _ sub).trans d.sub,?_⟩
  intro c
  have eq : RMS.squares d.P (fun i => (d.Q i).toFinset) (Y.image d.loc) c =
      RMS.squares d.P (rows d.h.L d.h.j d.h.f) Y (c ∘ d.loc) := by
    unfold RMS.squares
    apply sum_congr rfl
    intro i hi
    have same : linearAnswer (Y.image d.loc) (d.Q i).toFinset c =
        linearAnswer Y (rows d.h.L d.h.j d.h.f i) (c ∘ d.loc) := by
      rw [linearAnswer,linearAnswer,sum_image (fun _ hx _ hy => d.draw.inj (sub hx) (sub hy))]
      refine sum_congr rfl (fun v hv => ?_)
      simp only [incidence,d.columns hi (sub hv),Function.comp_apply]
    exact congrArg (fun t : ℤ => t.natAbs^2) same
  rw [eq]
  have l := low (c ∘ d.loc)
  rw [card] at l
  exact l

end PathDiscrepancy.Grid.Dyadic
