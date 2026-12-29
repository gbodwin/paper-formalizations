import VFTEmulators.Codebook
namespace VFTEmulators.Record
open Live Finset
open scoped Classical
noncomputable section
variable {V P J : Type} [DecidableEq V] [Fintype V] {k f L r d : ℕ}

/-- First keep the last quota of eligible paths, including the entire
boundary tie block. -/
theorem reverseQuota (E : Finset P) (ρ : P → ℕ) (q : ℕ)
    (ties : ∀ p ∈ E, (E.filter fun t => ρ t = ρ p).card ≤ q) :
    (E.filter fun p => (E.filter fun t => ρ p < ρ t).card < q).card ≤ 2*q := by
  let A := E.filter fun p => (E.filter fun t => ρ p < ρ t).card < q
  by_cases h : A.Nonempty
  · obtain ⟨p,hp,minimal⟩ := A.exists_min_image ρ h
    obtain ⟨he,small⟩ := mem_filter.mp hp
    have inc : A ⊆ (E.filter fun t => ρ t = ρ p) ∪ (E.filter fun t => ρ p < ρ t) := by
      intro t ht
      have m := (mem_filter.mp ht).1
      rcases (minimal t ht).eq_or_lt with a|a
      · exact mem_union_left _ (mem_filter.mpr ⟨m,a.symm⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨m,a⟩)
    exact (card_le_card inc).trans ((card_union_le ..).trans ((Nat.add_le_add (ties _ he)
      small.le).trans (two_mul q).ge))
  exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)).le.trans (Nat.zero_le _)

theorem compress {S : Graph V} (F : Sym2 V → Finset V) (small : ∀ e ∈ S, (F e).card ≤ f)
    (hk : 0 < k) (hr : 0 < r) (hl : 0 < L) (hf : 0 < f)
    (B : Finset J) (family : J → Finset P) (s : P → Finset (Label S k))
    (pos : ∀ j ∈ B, (family j).Nonempty)
    (cap : ∀ j ∈ B, Spread (cost f r L) (8*k) (family j) s)
    (len : ∀ j ∈ B, ∀ p ∈ family j, (s p).card ≤ k)
    (size : B.card < 2^r) :
    ∃ C ∈ book V f k L S.card, C.1 ⊆ S ∧
      (∀ e W, (e,W) ∈ C.2 → e ∈ S ∧ W = F e) ∧
      ∀ j ∈ B, ∃ p ∈ family j, ∀ x ∈ s p,
        edgeOf x ∈ C.1 ∧ (x.2.2 → (edgeOf x,F (edgeOf x)) ∈ C.2) := by
  have hw (i : Label S k) : 0 < cost f r L i := by
    unfold cost rate; split <;> positivity
  obtain ⟨U,bound,hit⟩ := short hw (by positivity : 0 < 8*k) B pos cap
    (fun j hj p hp => by have := len j hj p hp; omega) size
  obtain ⟨C,m,sub,ok,cover⟩ := pack U F small hk hr hl hf bound
  refine ⟨C,m,sub,ok,?_⟩
  intro j hj
  obtain ⟨p,hp,inc⟩ := hit j hj
  exact ⟨p,hp,fun x hx => cover _ (inc hx)⟩

/-- All lengths, all possible spanner sizes, and all packed records.
The bound on the number of input vertices uses one extra symbol for padding. -/
theorem simultaneous (X : Input V) (b : ℕ) (hd : 0 < d) (hf : 0 < f)
    (hl : Fintype.card V+1 ≤ 2^L) (hk : k ≤ Fintype.card V) :
    ∃ E : Finset (Length.Tape V d k), 2^(9*L)*E.card ≤ Fintype.card (Length.Tape V d k) ∧
      ∀ t ∉ E, ∀ m ≤ Fintype.card V * Fintype.card V,
        ∀ C ∈ book V f k L m, ∀ i : Fin k,
        Length.accurate X f k b (Length.full hd t) (t i) C →
        (Length.offer X f k b (Length.full hd t) (t i) (Length.screen X k C)).card <
          d^i.val*(m/(2048*k^2)+12*L) := by
  let N := Fintype.card V
  let M := Fintype.card (Length.Tape V d k)
  let Z (m : ℕ) (i : Fin k) :=
    Length.overflow X f b hd i (book V f k L m) (m/(2048*k^2)+12*L)
  have row (m) (i : Fin k) : 2^(12*L)*(Z m i).card ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(m/(2048*k^2)) by positivity)
    rw [← mul_assoc,← pow_add]
    exact (Length.uniform X f b hd i _ _).trans
      (Nat.mul_le_mul_right _ (bookSize _ hf hl))
  let D := range (N*N+1) ×ˢ (univ : Finset (Fin k))
  let A := fun x : ℕ × Fin k => Z x.1 x.2
  have count : D.card ≤ 2^(3*L) := by
    rw [card_product,card_univ,card_range,Fintype.card_fin,mul_comm 3,pow_mul]
    exact (show (N*N+1)*k ≤ (N+1)^3 by
      have h : k ≤ N := hk
      nlinarith [Nat.mul_le_mul_left (N*N+1) h]).trans (Nat.pow_le_pow_left hl _)
  refine ⟨D.biUnion A,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(3*L) by positivity)
    rw [← mul_assoc,← pow_add,show 3*L+9*L=12*L by omega]
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    have h := sum_le_sum (s := D) (fun x _ => row x.1 x.2)
    rw [sum_const,smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ count)
  intro t ok m hm C hc i trueCode
  apply lt_of_not_ge
  intro many
  apply ok
  exact mem_biUnion.mpr ⟨(m,i),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hm),
    mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,C,hc,trueCode,many⟩⟩⟩
end
end VFTEmulators.Record
