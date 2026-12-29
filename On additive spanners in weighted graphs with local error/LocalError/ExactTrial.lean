import LocalError.Retry
import LocalError.Trials

namespace LocalError.Network
open Finset
variable {V Ω : Type} [DecidableEq V] {N : Network V}
  {P : Finset (V × V)} {S : Finset Ω} {H : Ω → Finset (Sym2 V)} {c : ℝ} {m : ℕ}

structure ConstantTrial (N : Network V) (P : Finset (V × V)) (c : ℝ) (m : ℕ)
    (S : Finset Ω) (H : Ω → Finset (Sym2 V)) : Prop where
  live : S.Nonempty
  bound : ∀ f ∈ S, N.Valid (H f) ∧ (H f).card ≤ m
  success : ∀ z ∈ P, ∃ X ⊆ S, S.card ≤ 81*X.card ∧ ∀ f ∈ X, N.Good (H f) z c

theorem ConstantTrial.amplify (j : ℕ) (h2 : 128*80^j ≤ 81^j) (T : N.ConstantTrial P c m S H) :
    let D := Fintype.piFinset (δ := fun _ : Fin j => Ω) (fun _ => S)
    let K := fun f : Fin j → Ω => univ.biUnion (fun i => H (f i))
    N.Trial P c (j*m) D K := by
  classical
  intro D K
  have hd : D.card = S.card^j := by simp only [D,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  obtain ⟨a,ha⟩ := T.live
  refine ⟨⟨fun _ => a,Fintype.mem_piFinset.mpr (fun _ => ha)⟩,?_,?_⟩
  · intro f hf
    have hb (i) := T.bound _ (Fintype.mem_piFinset.mp hf i)
    refine ⟨validUnion _ (fun i => (hb i).1),?_⟩
    simpa using card_biUnion_le_card_mul univ (fun i => H (f i)) m (fun i _ => (hb i).2)
  · intro z hz
    obtain ⟨X,hx,hc,ht⟩ := T.success z hz
    let Y := Fintype.piFinset (δ := fun _ : Fin j => Ω) (fun _ => S \ X)
    refine ⟨Y,fun _ hf => Fintype.mem_piFinset.mpr
      (fun i => (mem_sdiff.mp (Fintype.mem_piFinset.mp hf i)).1),?_,?_⟩
    · have h1 : 81*(S \ X).card ≤ 80*S.card := by
        have := card_sdiff_add_card_eq_card hx
        omega
      rw [hd,show Y.card = (S \ X).card^j by simp only [Y,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]]
      apply Nat.le_of_mul_le_mul_left _ (show (0:ℕ) < 81^j by positivity)
      calc
        _ = 128*(81*(S \ X).card)^j := by rw [mul_pow,mul_left_comm]
        _ ≤ 128*(80*S.card)^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
        _ = 128*80^j*S.card^j := by rw [mul_pow,mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_right _ h2
    · intro f hf hno
      have hsome : ∃ i, f i ∈ X := by
        by_contra! hbad
        exact hno (Fintype.mem_piFinset.mpr (fun i =>
          mem_sdiff.mpr ⟨Fintype.mem_piFinset.mp hf i,hbad i⟩))
      obtain ⟨i,hi⟩ := hsome
      exact (ht _ hi).mono (inUnion (fun i => H (f i)) (mem_univ i))

theorem ConstantTrial.slack (T : N.ConstantTrial P c m S H) :
    ∃ K Q, N.Valid K ∧ K.card ≤ 400*m ∧ Q ⊆ P ∧ 128*Q.card ≤ P.card ∧
      ∀ z ∈ P, z ∉ Q → N.Good K z c := by
  apply (T.amplify 400 _).slack
  rw [show (400 : ℕ) = 200*2 by rfl,pow_mul,pow_mul]
  decide
end LocalError.Network
