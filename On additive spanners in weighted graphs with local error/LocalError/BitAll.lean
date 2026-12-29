import LocalError.BitTransfer
namespace LocalError.Bits
open Finset Network Bernoulli
variable {n : ℕ}

def fromBits {d j q : ℕ}
    (K : Finset (Fin n) → Finset (Fin n) → Finset (Sym2 (Fin n)))
    (f : Supply (stackSize n d j) q) :=
  match (read (stackCode n d j) q f).1 with
  | none => ∅
  | some g => stackGraph (List.finRange n) K g

/-- Two failure sources. The graph map is existential. The binary input
and the conversion to all label tapes are concrete. -/
theorem bitAll (N : Network (Fin n)) (r j q : ℕ) (hr : 0 < r)
    (hl : r^2 ≤ n) (he : n ≤ r^5) :
    let m := stackSize n (r^2) j
    ∃ (K : Finset (Fin n) → Finset (Fin n) → Finset (Sym2 (Fin n)))
      (D : Finset (Supply m q)),
      (2^q*128^j)*D.card ≤ (128^j+2^q*n^2)*Fintype.card (Supply m q) ∧
      (∀ f : Supply m q, bitReads (stackCode n (r^2) j) f ≤ width m*q ∧
        N.Valid (fromBits K f) ∧ (fromBits K f).card ≤ j*(244800*(n*r^2))) ∧
      ∀ f, f ∉ D → N.Spans univ (fromBits K f) 4 := by
  intro m
  have hd : 0 < r^2 := Nat.pow_pos hr
  have hn : 0 < Fintype.card (Fin n) := by simpa using hd.trans_le hl
  let e := stackCode n (r^2) j
  have hm : 0 < m := by
    have h := stacksExist (Fin n) j hd hn
    rw [Fintype.card_congr e,Fintype.card_fin] at h
    exact h
  have hv : (List.finRange n).toFinset = univ := by ext; simp
  obtain ⟨K,E,hf,hb,hg⟩ := N.tapeAll (List.finRange n) (List.nodup_finRange n) hv r j hr
    (by simpa using hl) (by simpa using he)
  conv at hf => rhs; lhs; rw [Fintype.card_fin]
  obtain ⟨D,hD,hout⟩ := failing e hm q _ _ E hf
  refine ⟨K,D,hD,?_,?_⟩
  · intro f
    refine ⟨(cost e hm q).1 f,?_⟩
    unfold fromBits
    cases h : (read (stackCode n (r^2) j) q f).1 with
    | none => simp [Valid]
    | some g =>
      have hc := (hb g).2.2
      conv at hc => rhs; rw [← mul_assoc blocks,Fintype.card_fin]
      exact ⟨(hb g).2.1,hc⟩
  intro f ho
  obtain ⟨g,ha,hh⟩ := hout f ho
  unfold fromBits
  unfold e at ha
  rw [ha]
  exact hg g hh

end LocalError.Bits
