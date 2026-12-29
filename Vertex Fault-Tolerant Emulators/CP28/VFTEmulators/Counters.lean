import VFTEmulators.MiddleHeavy

namespace VFTEmulators
open Finset
noncomputable section
variable {I T : Type*} [DecidableEq I] [DecidableEq T]
  {E : Finset I} {w : I → ℕ} {S : I → Finset T} {A D : ℕ}

def prior (E : Finset I) (w : I → ℕ) (S : I → Finset T) (e : I) (p : T) :=
  (E.filter fun a => w a < w e ∧ p ∈ S a).card

def fresh (E : Finset I) (w : I → ℕ) (S : I → Finset T) (A : ℕ) (e : I) :=
  (S e).filter fun p => prior E w S e p < A

theorem fresh_per_pair (hw : Set.InjOn w ↑E) (S : I → Finset T) (p : T) (A : ℕ) :
    (E.filter fun e => p ∈ fresh E w S A e).card ≤ A := by
  let B := E.filter fun e => p ∈ fresh E w S A e
  by_cases h : B.Nonempty
  · obtain ⟨e,he,hi⟩ := B.exists_max_image w h
    obtain ⟨mem,fr⟩ := mem_filter.mp he
    have small := (mem_filter.mp fr).2
    have sub : B.erase e ⊆ E.filter (fun a => w a < w e ∧ p ∈ S a) := by
      intro a ha
      obtain ⟨ne,b⟩ := mem_erase.mp ha
      obtain ⟨m,f⟩ := mem_filter.mp b
      have lt := lt_of_le_of_ne (hi a b) (fun eq => ne (hw m mem eq))
      exact mem_filter.mpr ⟨m,lt,(mem_filter.mp f).1⟩
    have le : (B.erase e).card ≤ prior E w S e p := card_le_card sub
    have eq := card_erase_add_one he
    change B.card ≤ A
    omega
  change B.card ≤ A
  rw [not_nonempty_iff_eq_empty.mp h]
  simp

omit [DecidableEq I] in
theorem saturated_per_edge (hA : 0 < A) (e : I)
    (h : ∑ p ∈ S e, prior E w S e p ≤ A*D) :
    (S e).card ≤ D + (fresh E w S A e).card := by
  let B := S e \ fresh E w S A e
  have above : ∀ p ∈ B, A ≤ prior E w S e p := by
    intro p hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    exact le_of_not_gt fun lt => b (mem_filter.mpr ⟨a,lt⟩)
  have bound := sum_le_sum above
  rw [sum_const,Nat.nsmul_eq_mul,mul_comm] at bound
  have size := Nat.le_of_mul_le_mul_left
    (bound.trans ((sum_le_sum_of_subset sdiff_subset).trans h)) hA
  have eq := card_sdiff_add_card_eq_card
    (show fresh E w S A e ⊆ S e from filter_subset ..)
  exact eq.ge.trans (Nat.add_le_add_right size _)

theorem counter_bound [Fintype T] (hw : Set.InjOn w ↑E) (hA : 0 < A)
    (h : ∀ e ∈ E, ∑ p ∈ S e, prior E w S e p ≤ A*D) :
    ∑ e ∈ E, (S e).card ≤ E.card*D + Fintype.card T*A := by
  have fr : ∑ e ∈ E, (fresh E w S A e).card ≤ Fintype.card T*A := by
    calc
      _ = ∑ e ∈ E, ∑ p : T, if p ∈ fresh E w S A e then 1 else 0 := by
        apply sum_congr rfl
        intro e _
        rw [← sum_filter,← card_eq_sum_ones]
        simp
      _ = ∑ p : T, ∑ e ∈ E, if p ∈ fresh E w S A e then 1 else 0 := sum_comm
      _ ≤ _ := by
        rw [← card_univ]
        apply sum_le_card_nsmul
        intro p _
        rw [← sum_filter,← card_eq_sum_ones]
        exact fresh_per_pair hw S p A
  have bound := sum_le_sum (s := E) (fun e he => saturated_per_edge hA e (h e he))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at bound
  exact bound.trans (Nat.add_le_add_left fr _)

variable {V : Type*} [DecidableEq V] [Fintype V] {G : Graph V} {rank : Sym2 V → ℕ}
  {F : Sym2 V → Finset V} {d f : ℕ}
local notation "N" => Fintype.card V

def counterEvent (G : Graph V) (rank : Sym2 V → ℕ) (F : Sym2 V → Finset V) (A d : ℕ) :=
  ∀ e ∈ G, ∑ p ∈ middles G rank F e, prior G rank (middles G rank F) e p ≤ A*d^2

theorem lemma_2_4 (hw : Set.InjOn rank ↑G) (hA : 0 < A)
    (h : counterEvent G rank F A d) :
    mu G rank F ≤ G.card*d^2 + N^2*A := by
  simpa [mu,pow_two] using counter_bound hw hA (S := middles G rank F) (D := d^2) h

theorem spanner_from_count (hg : LoopFree G) (hw : Set.InjOn rank ↑G)
    (hF : ∀ e ∈ G, (F e).card ≤ f) (hf : 1 ≤ f) (hn : 0 < N)
    (hA : 0 < A) (h : counterEvent G rank F A d) (hd : N*A ≤ d^3) :
    G.card ≤ 8*N*f + 16*N*d := by
  rcases lemma_2_6 hg hw hF hf hn with small | big
  · omega
  have step := big.trans (Nat.mul_le_mul_left _ (lemma_2_4 hw hA h))
  by_contra! high
  have a : 16*N*d < G.card := by omega
  have le : N^2*A ≤ G.card*d^2 := by
    calc
      _ = N*(N*A) := by ring
      _ ≤ N*d^3 := Nat.mul_le_mul_left _ hd
      _ = N*d*d^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith only [a,Nat.zero_le (N*d)])
  have low : G.card^3 ≤ G.card*(16*N*d)^2 := by
    refine step.trans ?_
    calc
      _ ≤ 128*N^2*(G.card*d^2+G.card*d^2) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left le _)
      _ = _ := by ring
  have strict := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left a (by decide : 2 ≠ 0))
    (show 0 < G.card by omega)
  rw [show G.card^3 = G.card*G.card^2 by ring] at low
  exact (not_lt_of_ge low) strict

end
end VFTEmulators
