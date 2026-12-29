import PolynomialVFT.FiveLabels
noncomputable section
namespace PolynomialVFT.Range52
open Finset Separate Conditional
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {q p d : ℕ}

theorem short_fold [Fact p.Prime] (rank : V ≃ Fin (Fintype.card V)) (hn : q < Fintype.card V)
    (hq : 3 ≤ q) (hs' : 2*q ≤ 3*(p/2)) (hp : 3*q ≤ 2*p) (hu : p < 2*q) (hd : 1 ≤ d)
    (hvol : Fintype.card V ≤ q^(d+1)) (hl : d ≤ depth V)
    (hgap : 2*q*d ≤ (d+1)*p) : Supply rank q (d+1) (2*q) := by
  obtain ⟨j,hj⟩ := Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) (by omega)
  have hs : 2 ≤ p/2 := by omega
  let h := hashes (n := Fintype.card V) (p := p) q (p/2) d
  refine ⟨ZMod p,_,fun a => h a ∘ rank,Fintype.card_pos,by rw [ZMod.card];omega,?_,?_,?_,
    fun i => Or.inr ⟨p,i.val,d,hu,i.val_lt,hl,fun x => realized hu i (rank x) d⟩⟩
  · intro a b hab
    apply unique (n := Fintype.card V) (p := p) (q := q) (by omega) hu hs hd (by omega)
    funext z
    simpa [h] using congrFun hab (rank.symm z)
  · intro x y hxy
    rw [ZMod.card]
    exact (Nat.mul_le_mul_left _ (collision (p := p) (by omega) (by omega) hu
      (hvol.trans (room d hd hp hs')) _ _ (rank.injective.ne hxy))).trans
        (by nlinarith only [hgap])
  · intro a y
    have hv : count (fun x => (h a ∘ rank) x = y) ≤ count (fun z => h a z = y) := by
      rw [count_def,count_def]
      apply card_le_card_of_injOn rank
      · exact fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      · exact rank.injective.injOn
    refine (Nat.mul_le_mul_left q (hv.trans (fiber (p := p) (by omega) (by omega) hu d a y))).trans ?_
    nlinarith only [Nat.mul_le_mul_right (Fintype.card V/(p/2)) hs',
      Nat.mul_div_le (Fintype.card V) (p/2),hn]

theorem tiny (rank : V ≃ Fin (Fintype.card V)) (hq : 2 ≤ q) (hu : q ≤ 4)
    (hn : q ≤ Fintype.card V) : Supply rank q (Nat.clog q (Fintype.card V)) (2*q) := by
  have : NeZero q := ⟨by omega⟩
  by_cases he : Fintype.card V ≤ q ∨ q ≤ Nat.clog q (Fintype.card V)
  · exact weaken (simple_case rank hn he) (by omega)
  push Not at he
  have hd : 1 < Nat.clog q (Fintype.card V) :=
    (Nat.lt_clog_iff_pow_lt hq).mpr (by simpa using he.1)
  obtain ⟨d,hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.clog q (Fintype.card V) ≠ 0)
  have hvol := Nat.le_pow_clog hq (Fintype.card V)
  have hl := depth_bound (V := V) hq
  rw [hd'] at hvol ⊢
  rcases (by omega : q = 3 ∨ q = 4) with rfl|rfl
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact short_fold (p := 5) rank he.1 (by decide) (by decide) (by decide) (by decide)
      (by omega) hvol (by omega) (by omega)
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact short_fold (p := 7) rank he.1 (by decide) (by decide) (by decide) (by decide)
      (by omega) hvol (by omega) (by omega)

theorem forty_nine (rank : V ≃ Fin (Fintype.card V)) (hn : 49 ≤ Fintype.card V) :
    Supply rank 49 (Nat.clog 49 (Fintype.card V)) 98 := by
  by_cases he : Fintype.card V ≤ 49 ∨ 49 ≤ Nat.clog 49 (Fintype.card V)
  · exact weaken (simple_case rank hn he) (by decide)
  push Not at he
  exact near rank (by decide) he.1 rfl (by decide : Nat.Prime 97)
    (by decide) (by decide) (by omega)

theorem prime_cover (hq : 6 ≤ q) (hu : q ≤ 125) :
    ∃ p, Nat.Prime p ∧ 3*q ≤ 2*p ∧ p < 2*q := by
  by_cases h11 : q ≤ 7
  · exact ⟨11,by decide,by omega,by omega⟩
  by_cases h13 : q ≤ 8
  · exact ⟨13,by decide,by omega,by omega⟩
  by_cases h17 : q ≤ 11
  · exact ⟨17,by decide,by omega,by omega⟩
  by_cases h23 : q ≤ 15
  · exact ⟨23,by decide,by omega,by omega⟩
  by_cases h29 : q ≤ 19
  · exact ⟨29,by decide,by omega,by omega⟩
  by_cases h37 : q ≤ 24
  · exact ⟨37,by decide,by omega,by omega⟩
  by_cases h47 : q ≤ 31
  · exact ⟨47,by decide,by omega,by omega⟩
  by_cases h61 : q ≤ 40
  · exact ⟨61,by decide,by omega,by omega⟩
  by_cases h79 : q ≤ 52
  · exact ⟨79,by decide,by omega,by omega⟩
  by_cases h103 : q ≤ 68
  · exact ⟨103,by decide,by omega,by omega⟩
  by_cases h131 : q ≤ 87
  · exact ⟨131,by decide,by omega,by omega⟩
  by_cases h173 : q ≤ 115
  · exact ⟨173,by decide +kernel,by omega,by omega⟩
  exact ⟨211,by decide +kernel,by omega,by omega⟩

/-- Alternative implementations. The first has the packet bucket ceiling.
The second uses the Rapid interface with its sixfold balance bound. -/
theorem linear_cover (rank : V ≃ Fin (Fintype.card V)) (hq : 2 ≤ q)
    (hn : q ≤ Fintype.card V)
    (hs : q ≤ max 125 ((Nat.clog q (Fintype.card V))^3)) :
    SwapGuarantee q (Fintype.card V) 3 ∨
    Supply rank q (Nat.clog q (Fintype.card V)) (2*q) := by
  by_cases hl : q ≤ 4
  · exact Or.inr (tiny rank hq hl hn)
  by_cases hf : q = 5
  · subst q; exact Or.inl (five_labels hn)
  by_cases hd : 5 ≤ Nat.clog q (Fintype.card V)
  · have h : 125 ≤ (Nat.clog q (Fintype.card V))^3 := Nat.pow_le_pow_left hd 3
    rw [max_eq_right h] at hs
    exact Or.inl (swaps_twelve (by omega) hn (Or.inl ⟨hd,hs⟩))
  have hh : (Nat.clog q (Fintype.card V))^3 ≤ 125 := Nat.pow_le_pow_left (by omega : _ ≤ 5) 3
  rw [max_eq_left hh] at hs
  have : NeZero q := ⟨by omega⟩
  rcases hn.eq_or_lt with he|he
  · exact Or.inr (weaken (simple_case rank hn (Or.inl he.ge)) (by omega))
  obtain ⟨p,hp,h1,h2⟩ := prime_cover (by omega) hs
  exact Or.inr (near rank (by omega) he rfl hp h1 h2
    ((Nat.mul_le_mul_left (2*q-p) (by omega : Nat.clog q (Fintype.card V) ≤ 4)).trans (by omega)))

end PolynomialVFT.Range52
