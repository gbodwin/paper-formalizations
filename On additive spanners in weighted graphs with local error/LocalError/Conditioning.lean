import LocalError.Exchange

namespace LocalError.Bernoulli
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {t : ℕ}
  {B : Finset (Fin t)} {S : Finset (V → Fin t)} {cap k : ℕ}

theorem Protected.rate (h : Protected S B cap k) (A : Finset V) (i j : ℕ)
    (ht : 0 < t) (hn : 0 < Fintype.card V)
    (ha : t ≤ i*(A.card*B.card)) (hc : Fintype.card V ≤ j*(A.card*(cap-k))) :
    S.card ≤ (1+i+j)*(hits S B A).card := by
  let D := S.filter (fun f => Disjoint A (roots B f))
  let L := D.filter (fun f => (roots B f).card < cap)
  let U := D.filter (fun f => ¬(roots B f).card < cap)
  have defD : D.card + (hits S B A).card = S.card := card_filter_add_card_filter_not _
  have defL : L.card + U.card = D.card := card_filter_add_card_filter_not _
  have hd : D ⊆ S := filter_subset _ _
  have hm : ∀ f ∈ D, Disjoint A (roots B f) := fun _ hf => (mem_filter.mp hf).2
  have low : L.card ≤ i*(hits S B A).card := by
    have hl : L ⊆ D := filter_subset _ _
    have bound := h.spare A L (hl.trans hd) (fun f hf => hm f (hl hf))
      (fun _ hf => (mem_filter.mp hf).2)
    apply Nat.le_of_mul_le_mul_right _ ht
    apply (Nat.mul_le_mul_left _ ha).trans
    rw [mul_left_comm, mul_assoc i]
    exact Nat.mul_le_mul_left _ bound
  have high : U.card ≤ j*(hits S B A).card := by
    have hu : U ⊆ D := filter_subset _ _
    have bound := h.full A U (hu.trans hd) (fun f hf => hm f (hu hf)) (fun f hf =>
      le_antisymm (mem_filter.mp (h.1 (hd (hu hf)))).2 (le_of_not_gt (mem_filter.mp hf).2))
    apply Nat.le_of_mul_le_mul_right _ hn
    apply (Nat.mul_le_mul_left _ hc).trans
    rw [mul_left_comm,mul_assoc j]
    exact Nat.mul_le_mul_left _ bound
  rw [add_mul,add_mul,one_mul]
  omega

theorem firstProtected (V : Type) [Fintype V] [DecidableEq V] (B : Finset (Fin t)) (cap : ℕ) :
    Protected (accepts V B cap) B cap 0 :=
  ⟨Subset.rfl,fun _ _ => ⟨∅,empty_subset _,le_rfl,fun _ h _ => h⟩⟩

theorem secondProtected (B : Finset (Fin t)) (cap : ℕ) (A : Finset V) :
    Protected (hits (accepts V B cap) B A) B cap 1 := by
  refine ⟨filter_subset _ _,?_⟩
  intro f hf
  obtain ⟨x,hx,hr⟩ := not_disjoint_iff.mp (mem_filter.mp hf).2
  refine ⟨{x},singleton_subset_iff.mpr hr,by simp,?_⟩
  exact fun g hg h => mem_filter.mpr ⟨hg,not_disjoint_iff.mpr
    ⟨x,hx,singleton_subset_iff.mp h⟩⟩

theorem Protected.meanCap (h : Protected S B cap k) (A : Finset V) (i : ℕ)
    (ht : 0 < t) (hn : 0 < Fintype.card V) (ha : t ≤ i*(A.card*B.card))
    (hcap : cap = Fintype.card V*B.card/t) (hk : k < cap) (hk' : k ≤ 1) :
    S.card ≤ (1+i+3*i)*(hits S B A).card := by
  refine h.rate A i (3*i) ht hn ha ?_
  have hB : 0 < B.card := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (ht.trans_le ha))
  apply Nat.le_of_mul_le_mul_right _ hB
  calc
    _ ≤ t*(cap+1) := by rw [hcap]; exact (Nat.lt_mul_div_succ _ ht).le
    _ ≤ (i*(A.card*B.card))*(3*(cap-k)) := Nat.mul_le_mul ha (by omega)
    _ = _ := by ring

theorem meanSingle (B : Finset (Fin t)) (A : Finset V)
    (ht : 0 < t) (hn : 0 < Fintype.card V) (ha : t ≤ A.card*B.card) :
    let S := accepts V B (Fintype.card V*B.card/t)
    S.card ≤ 5*(hits S B A).card := by
  have hc : 0 < Fintype.card V*B.card/t := Nat.div_pos
    (ha.trans (Nat.mul_le_mul_right _ (card_le_univ _))) ht
  exact (firstProtected V B _).meanCap A 1 ht hn (by simpa using ha) rfl hc (by decide)

theorem meanBoth (B : Finset (Fin t)) (A C : Finset V)
    (ht : 0 < t) (hn : 0 < Fintype.card V)
    (ha : t ≤ 2*(A.card*B.card)) (hc : t ≤ 2*(C.card*B.card))
    (hcap : 2*t ≤ Fintype.card V*B.card) :
    let S := accepts V B (Fintype.card V*B.card/t)
    S.card ≤ 81*(hits (hits S B A) B C).card := by
  intro S
  have h2 : 2 ≤ Fintype.card V*B.card/t := (Nat.le_div_iff_mul_le ht).mpr hcap
  have h1 : S.card ≤ 9*(hits S B A).card :=
    (firstProtected V B _).meanCap A 2 ht hn ha rfl (by omega) (by decide)
  have h3 : (hits S B A).card ≤ 9*(hits (hits S B A) B C).card :=
    (secondProtected B _ A).meanCap C 2 ht hn hc rfl (by omega) (by decide)
  omega

end LocalError.Bernoulli
