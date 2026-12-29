import PartialEFT.Padding

namespace PartialEFT.Incidence
open Finset Graph
variable {N f C q : ℕ} {L R E : Type} [Fintype L] [Fintype R] [Fintype E]
  {I : Incidence L R E}

/-- Only the scale selected for this input needs a geometric witness. -/
theorem atScale (n : 2 ≤ N) (growth : N ≤ (C*f)^11) (cap : f ≤ N)
    (hq : 0 < q) (ok : fits N f q) (fail : ¬fits N f (4*q)) (h : I.Data q 8) :
    Witness N f (4^3*(16*loss C)^8) := by
  obtain ⟨a,ha,u,v⟩ := rounded hq ok.1
  obtain ⟨lo,hi⟩ := size_bracket growth ok fail ha u v
  let V := (L × Fin a) ⊕ (R × Fin (q*a))
  let M := Fintype.card V
  have counts : q^11*a ≤ M ∧ M ≤ 16*q^11*a := by
    simp only [M,V,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    refine ⟨(Nat.mul_le_mul_right _ h.points).trans (Nat.le_add_right _ _),?_⟩
    apply (Nat.add_le_add (Nat.mul_le_mul_right a h.points')
      (Nat.mul_le_mul_right (q*a) h.lines)).trans
    exact le_of_eq (by ring)
  have fits' : M ≤ N := counts.2.trans lo
  have comparable : N ≤ loss C * M := hi.trans (Nat.mul_le_mul_left _ counts.1)
  let _ := weightOrder (fun _ : Copy E a (q*a) => 1)
  let G := (I.lift a (q*a)).graph
  have raw : Lower V _ G 8 f q := fixedCopies h hq ha u v
  let padded := G.pad (N-M)
  have eq : Fintype.card (V ⊕ Fin (N-M)) = N := by
    rw [Fintype.card_sum,Fintype.card_fin, Nat.add_sub_of_le fits']
  have data : Lower _ _ padded (8*loss C) f N := by
    unfold Lower
    rw [eq]
    refine ⟨le_rfl,?_,fun H eft => ?_⟩
    · apply comparable.trans
      exact (Nat.mul_le_mul_left _ raw.2.1).trans (le_of_eq (by ring))
    · obtain ⟨b,d⟩ := raw.2.2 H (pad_eft eft)
      refine ⟨b,?_⟩
      calc
        _ ≤ f^3*(loss C*M)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left comparable _)
        _ = (loss C)^8*(f^3*M^8) := by ring
        _ ≤ (loss C)^8*(4^3*(2*8)^8*H.card^7) := Nat.mul_le_mul_left _ d
        _ = _ := by ring
  obtain ⟨W,B,iw,ib,io,J,s,hj⟩ := selectExact n data
  have z := s.trans eq
  refine ⟨W,B,iw,ib,io,J,z,fun H eft => ?_⟩
  obtain ⟨a,b,d⟩ := hj.2.2 H eft
  rw [z] at b d
  exact ⟨a,by simpa only [← mul_assoc, Nat.reduceMul] using b,d cap⟩

/-- A strengthening under the actual spacing of Ree–Tits field sizes.
There is no monotonicity assumption on f and no subsequence of N. -/
theorem exact_order (geo : Geometry) (n : 2^29 ≤ N) (hf : 2 ≤ f)
    (growth : N ≤ (C*f)^11) (cap : f ≤ N) :
    Witness N f (4^3*(16*loss C)^8) := by
  obtain ⟨i,ok,fail⟩ := pickScale n cap hf
  obtain ⟨X,Y,A,ix,iy,ia,dx,dy,J,h⟩ := geo i
  have pos : 0 < fieldSize i := by have := field_ge i; omega
  exact atScale (by omega) growth cap pos ok fail (order_data h pos).toData

end PartialEFT.Incidence
