import LocalError.Bernoulli
import LocalError.PlusTwo

namespace LocalError.Network
open Finset
variable {V Ω : Type} [DecidableEq V] {N : Network V}
  {P : Finset (V × V)} {S : Finset Ω} {H : Ω → Finset (Sym2 V)} {c : ℝ} {m : ℕ}

structure Trial (N : Network V) (P : Finset (V × V)) (c : ℝ) (m : ℕ)
    (S : Finset Ω) (H : Ω → Finset (Sym2 V)) : Prop where
  live : S.Nonempty
  bound : ∀ f ∈ S, N.Valid (H f) ∧ (H f).card ≤ m
  tail : ∀ z ∈ P, ∃ X ⊆ S, 128*X.card ≤ S.card ∧ ∀ f ∈ S, f ∉ X → N.Good (H f) z c

theorem Trial.slack (T : N.Trial P c m S H) :
    ∃ K Q, N.Valid K ∧ K.card ≤ m ∧ Q ⊆ P ∧ 128*Q.card ≤ P.card ∧
      ∀ z ∈ P, z ∉ Q → N.Good K z c := by
  classical
  let Q := fun f => P.filter (fun z => ¬N.Good (H f) z c)
  have h : 128 * (∑ f ∈ S, (Q f).card) ≤ P.card*S.card := by
    simp only [Q, card_filter]
    rw [sum_comm,mul_sum,← smul_eq_mul,← sum_const]
    refine sum_le_sum ?_
    intro z hz
    obtain ⟨X,_,hx,ht⟩ := T.tail z hz
    rw [← card_filter]
    apply le_trans _ hx
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro f hf
    obtain ⟨hf,hbad⟩ := mem_filter.mp hf
    exact Classical.byContradiction (fun hn => hbad (ht f hf hn))
  obtain ⟨f,hf,hmin⟩ := exists_min_image S (fun f => (Q f).card) T.live
  refine ⟨H f,Q f,(T.bound f hf).1,(T.bound f hf).2,filter_subset _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr T.live)
    rw [mul_assoc,mul_comm (Q f).card,← smul_eq_mul S.card,← sum_const]
    exact (Nat.mul_le_mul_left _ (sum_le_sum hmin)).trans h
  · intro z hz hq
    exact Classical.byContradiction (fun hn => hq (mem_filter.mpr ⟨hz,hn⟩))

/-- Independent accepted trials. With uniform draws, the probability of
any failure is bounded above by |P| / 128^j for every j. -/
theorem Trial.repeatBound (T : N.Trial P c m S H) (j : ℕ) :
    let D := Fintype.piFinset (δ := fun _ : Fin j => Ω) (fun _ => S)
    let K := fun f : Fin j → Ω => univ.biUnion (fun i => H (f i))
    D.card = S.card^j ∧ D.Nonempty ∧
    (∀ f ∈ D, N.Valid (K f) ∧ (K f).card ≤ j*m) ∧
    ∃ E ⊆ D, 128^j * E.card ≤ P.card * D.card ∧ ∀ f ∈ D, f ∉ E → N.Spans P (K f) c := by
  classical
  intro D K
  have hd : D.card = S.card^j := by simp [D,Fintype.card_piFinset]
  have bound (f) (hf : f ∈ D) : N.Valid (K f) ∧ (K f).card ≤ j*m := by
    have hb (i) := T.bound _ (Fintype.mem_piFinset.mp hf i)
    refine ⟨validUnion _ (fun i => (hb i).1),?_⟩
    simpa using card_biUnion_le_card_mul univ (fun i => H (f i)) m (fun i _ => (hb i).2)
  refine ⟨hd,card_pos.mp (hd.symm ▸ Nat.pow_pos (card_pos.mpr T.live)),bound,?_⟩
  choose! X hx hc ht using T.tail
  let Y := fun z => Fintype.piFinset (δ := fun _ : Fin j => Ω) (fun _ => X z)
  have sub : P.biUnion Y ⊆ D := by
    intro f hf
    obtain ⟨z,hz,hf⟩ := mem_biUnion.mp hf
    exact Fintype.mem_piFinset.mpr (fun i => hx z hz (Fintype.mem_piFinset.mp hf i))
  refine ⟨P.biUnion Y,sub,?_,?_⟩
  · apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum,← smul_eq_mul,← sum_const]
    refine sum_le_sum (fun z hz => ?_)
    rw [hd,show (Y z).card = (X z).card^j by simp [Y,Fintype.card_piFinset],← mul_pow]
    exact Nat.pow_le_pow_left (hc z hz) j
  · intro f hf h
    refine ⟨(bound f hf).1,?_⟩
    intro z hz
    have hno : f ∉ Y z := fun hy => h (mem_biUnion.mpr ⟨z,hz,hy⟩)
    simp only [Y,Fintype.mem_piFinset] at hno
    obtain ⟨i,hi⟩ := not_forall.mp hno
    exact (ht z hz _ (Fintype.mem_piFinset.mp hf i) hi).mono
      (inUnion (fun i => H (f i)) (mem_univ i))
end LocalError.Network
