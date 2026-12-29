import PartialEFT.DirectMean
import PartialEFT.Joint

namespace PartialEFT
open Finset

namespace Graph
variable {V E : Type} [LinearOrder E] {G : Graph V E} {H : Finset E}
  {B : Finset (E × E)} {r m : ℕ}

/-- L570. The surviving pairs are precisely the restriction to surviving edges. -/
theorem sampled_strong (strong : G.Strong H B r) (A : Finset (Fin m)) (c : E → Fin m) :
    G.Strong (sampled H A c) (pairsKept B A c) r := by
  have keep (d : E) : d ∈ sampled H A c ↔ d ∈ H ∧ c d ∈ A := by
    simp [sampled,drawn]
  have pair (z : E × E) : z ∈ pairsKept B A c ↔ z ∈ B ∧ c z.1 ∈ A ∧ c z.2 ∈ A := by
    simp [pairsKept,drawn]
  constructor
  · intro z h
    obtain ⟨mem,x,y⟩ := (pair z).mp h
    obtain ⟨l,j,k⟩ := strong.1 z mem
    exact ⟨(keep _).mpr ⟨l,x⟩,(keep _).mpr ⟨j,y⟩,k⟩
  · intro e he s t l p w hs len earlier
    obtain ⟨i,x⟩ := (keep e).mp he
    obtain ⟨d,m,b⟩ := strong.2 e i s t l p w hs len fun d hd =>
      ⟨((keep d).mp (earlier d hd).1).1,(earlier d hd).2⟩
    exact ⟨d,m,(pair _).mpr ⟨b,x,((keep d).mp (earlier d m).1).2⟩⟩
end Graph

namespace Incidence
variable {L R E : Type} {I : Incidence L R E} {n q c f a x : ℕ}

theorem polygon_iff (I : Incidence L R E) :
    I.Girth16 ↔ ∀ j, 2 ≤ j → j ≤ 7 → ¬I.Polygon j := by
  refine ⟨?_,I.corollaryB3_girth⟩
  rintro h j _ upper ⟨e,p,w,_,miss,len⟩
  have := h e p w miss
  omega

/-- Either copied side has order Θ(n^(21/22) f^(1/2)), cleared to power 22. -/
theorem copied_side (nl : q^11 ≤ n) (nu : n ≤ c*q^11)
    (fl : q*a^2 ≤ f) (fu : f ≤ 4*q*a^2)
    (xl : q^11*a ≤ x) (xu : x ≤ c*q^11*a) :
    n^21*f^11 ≤ c^21*4^11*x^22 ∧ x^22 ≤ c^22*n^21*f^11 := by
  constructor
  · calc
      _ ≤ (c*q^11)^21*(4*q*a^2)^11 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left nu _) (Nat.pow_le_pow_left fu _)
      _ = c^21*4^11*(q^11*a)^22 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left xl _)
  · calc
      _ ≤ (c*q^11*a)^22 := Nat.pow_le_pow_left xu _
      _ = c^22*(q^11)^21*(q*a^2)^11 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nl _))
        (Nat.pow_le_pow_left fl _)

variable [Fintype L] [Fintype R] [Fintype E]

/-- L958–1010. Both directions for the raw copied graph, before any padding
or selection of an alternative graph for the linear term. -/
theorem copied_counts (h : I.FullData q c) (ab : a*(q*a) ≤ f) (fu : f ≤ 4*q*a^2) :
    let n := Fintype.card L
    let X := Fintype.card (L × Fin a)
    let Y := Fintype.card (R × Fin (q*a))
    let N := Fintype.card ((L × Fin a) ⊕ (R × Fin (q*a)))
    let M := Fintype.card (Copy E a (q*a))
    (n^21*f^11 ≤ c^21*4^11*X^22 ∧ X^22 ≤ c^22*n^21*f^11) ∧
    (n^21*f^11 ≤ c^21*4^11*Y^22 ∧ Y^22 ≤ c^22*n^21*f^11) ∧
    (n^12*f^11 ≤ c^12*4^11*M^11 ∧ M^11 ≤ c^22*n^12*f^11) ∧
    (f^3*N^8 ≤ 4^3*(2*c)^8*M^7 ∧ M^7 ≤ c^14*f^3*N^8) := by
  intro n X Y N M
  obtain ⟨_,⟨nl,nu⟩,⟨rl,ru⟩,ml,mu⟩ := fullB3 h
  have fl : q*a^2 ≤ f := (le_of_eq (by ring : q*a^2 = a*(q*a))).trans ab
  have xl : q^11*a ≤ X := by simpa [X] using Nat.mul_le_mul_right a nl
  have xu : X ≤ c*q^11*a := by simpa [X] using Nat.mul_le_mul_right a nu
  have yl : q^11*a ≤ Y := by
    simpa [Y] using (le_of_eq (by ring : q^11*a = q^10*(q*a))).trans
      (Nat.mul_le_mul_right (q*a) rl)
  have yu : Y ≤ c*q^11*a := by
    simpa [Y] using (Nat.mul_le_mul_right (q*a) ru).trans
      (le_of_eq (by ring : c*q^10*(q*a) = c*q^11*a))
  have eq : N = X+Y := by simp [N,X,Y]
  have low : q^11*a ≤ N := by omega
  have high : N ≤ 2*c*q^11*a := by
    rw [show 2*c*q^11*a = c*q^11*a + c*q^11*a by ring]; omega
  have l : q^13*a^2 ≤ M := by
    simpa [M,Copy] using (le_of_eq (by ring : q^13*a^2 = q^12*(a*(q*a)))).trans
      (Nat.mul_le_mul_right (a*(q*a)) ml)
  have u : M ≤ c^2*q^13*a^2 := by
    simpa [M,Copy] using (Nat.mul_le_mul_right (a*(q*a)) mu).trans
      (le_of_eq (by ring : c^2*q^12*(a*(q*a)) = c^2*q^13*a^2))
  refine ⟨copied_side nl nu fl fu xl xu,copied_side nl nu fl fu yl yu,⟨?_,?_⟩,?_,?_⟩
  · calc
      _ ≤ (c*q^11)^12*(4*q*a^2)^11 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left nu _) (Nat.pow_le_pow_left fu _)
      _ = c^12*4^11*(q^13*a^2)^11 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)
  · calc
      _ ≤ (c^2*q^13*a^2)^11 := Nat.pow_le_pow_left u _
      _ = c^22*(q^11)^12*(q*a^2)^11 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nl _))
        (Nat.pow_le_pow_left fl _)
  · calc
      _ ≤ (4*q*a^2)^3*(2*c*q^11*a)^8 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left fu _) (Nat.pow_le_pow_left high _)
      _ = 4^3*(2*c)^8*(q^13*a^2)^7 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)
  · calc
      _ ≤ (c^2*q^13*a^2)^7 := Nat.pow_le_pow_left u _
      _ = c^14*(q*a^2)^3*(q^11*a)^8 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fl _))
        (Nat.pow_le_pow_left low _)

end Incidence
end PartialEFT
