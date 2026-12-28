import RestorableShortestPaths.CoreApplications
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Counting attachment edges in Lemma 32

We count uniformly over the σ-element center sets, without assuming
independence between sampling steps. For a deficient set C and a neighbor
x outside C, map (C,x) to (C ∪ {x},x). This is injective, and the new
set contains at most f+1 neighbors. Averaging gives an actual center set
with at most (f+1)n²/σ attachments. Repeated undirected edges can only
reduce the size of the eventual output.
-/

namespace RestorableShortestPaths.Cluster

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {f σ : Nat}

def choices (V : Type u) [Fintype V] (σ : Nat) : Finset (Finset V) :=
  Finset.univ.powersetCard σ

omit [DecidableEq V] in
theorem choices_card (σ : Nat) : (choices V σ).card = (Fintype.card V).choose σ := by
  rw [choices,Finset.card_powersetCard,Finset.card_univ]

omit [DecidableEq V] in
theorem mem_choices {C : Finset V} : C ∈ choices V σ ↔ C.card = σ :=
  Finset.mem_powersetCard_univ

def outside (N C : Finset V) (f : Nat) : Finset V :=
  if (N ∩ C).card ≤ f then N \ C else ∅

def inside (N C : Finset V) (f : Nat) : Finset V :=
  if (N ∩ C).card ≤ f+1 then N ∩ C else ∅

private theorem outside_count (N : Finset V) (σ f : Nat) :
    (∑ C ∈ choices V σ, (outside N C f).card) ≤ (Fintype.card V).choose (σ+1) * (f+1) := by
  let A : Finset (Σ _ : Finset V, V) := (choices V σ).sigma (fun C => outside N C f)
  let B : Finset (Σ _ : Finset V, V) := (choices V (σ+1)).sigma (fun C => inside N C f)
  let g : (Σ _ : Finset V, V) → (Σ _ : Finset V, V) := fun z => ⟨insert z.2 z.1,z.2⟩
  have pull {C : Finset V} {x : V} (h : (⟨C,x⟩ : Σ _ : Finset V, V) ∈ A) :
      C.card = σ ∧ (N ∩ C).card ≤ f ∧ x ∈ N ∧ x ∉ C := by
    obtain ⟨hC,hx⟩ := Finset.mem_sigma.mp h
    change x ∈ outside N C f at hx
    unfold outside at hx
    split at hx
    · exact ⟨mem_choices.mp hC,by assumption,Finset.mem_sdiff.mp hx⟩
    · exact False.elim (Finset.notMem_empty _ hx)
  have hcard : A.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn g
    · rintro ⟨C,x⟩ h
      obtain ⟨hC,hsmall,hx,hnot⟩ := pull h
      refine Finset.mem_sigma.mpr ⟨mem_choices.mpr ?_,?_⟩
      · exact (Finset.card_insert_of_notMem hnot).trans (congrArg Nat.succ hC)
      · change x ∈ inside N (insert x C) f
        have hlt : (N ∩ insert x C).card ≤ f+1 := by
          rw [Finset.inter_insert_of_mem hx]
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hsmall)
        rw [inside,ite_eq_left hlt]
        exact Finset.mem_inter.mpr ⟨hx,Finset.mem_insert_self _ _⟩
    · rintro ⟨C,x⟩ h ⟨D,y⟩ h' he
      have h₁ := (pull h).2.2.2
      have h₂ := (pull h').2.2.2
      have hxy : x = y := congrArg (fun z : Σ _ : Finset V, V => z.2) he
      subst y
      have hCD : insert x C = insert x D := congrArg Sigma.fst he
      have hsame := congrArg (fun A : Finset V => A.erase x) hCD
      simp only [Finset.erase_insert h₁,Finset.erase_insert h₂] at hsame
      rw [hsame]
  unfold A B at hcard
  rw [Finset.card_sigma,Finset.card_sigma] at hcard
  refine hcard.trans ?_
  calc
    _ ≤ ∑ _C ∈ choices V (σ+1), (f+1) := by
      apply Finset.sum_le_sum
      intro C _
      unfold inside
      split
      · assumption
      · simp
    _ = _ := by simp [choices_card]

/-- Take f+1 distinct center neighbors if possible. Otherwise retain
every neighbor, including all the noncenter neighbors. -/
noncomputable def pick (N C : Finset V) (f : Nat) : Finset V :=
  if h : f+1 ≤ (N ∩ C).card then (Finset.exists_subset_card_eq h).choose else N

omit [Fintype V] in
theorem pick_spec (N C : Finset V) (f : Nat) :
    pick N C f = N ∨ (pick N C f ⊆ N ∩ C ∧ (pick N C f).card = f+1) := by
  unfold pick
  split
  · exact Or.inr (Finset.exists_subset_card_eq (by assumption)).choose_spec
  · exact Or.inl rfl

omit [Fintype V] in
theorem pick_subset (N C : Finset V) (f : Nat) : pick N C f ⊆ N := by
  rcases pick_spec N C f with h | h
  · exact h.le
  · exact h.1.trans Finset.inter_subset_left

omit [Fintype V] in
private theorem pick_count (N C : Finset V) (f : Nat) :
    (pick N C f).card ≤ f+1 + (outside N C f).card := by
  by_cases h : f+1 ≤ (N ∩ C).card
  · rw [pick,dite_eq_left h,(Finset.exists_subset_card_eq h).choose_spec.2]
    exact Nat.le_add_right _ _
  · rw [pick,dite_eq_right h,outside,ite_eq_left (by omega)]
    have := Finset.card_inter_add_card_sdiff N C
    omega

private theorem expected (N : Finset V) (hσ : σ ≤ Fintype.card V) (f : Nat) :
    σ * (∑ C ∈ choices V σ, (pick N C f).card) ≤
      (Fintype.card V).choose σ * ((f+1) * Fintype.card V) := by
  let n := Fintype.card V
  have hout : σ * (∑ C ∈ choices V σ, (outside N C f).card) ≤ n.choose σ * ((f+1)*(n-σ)) := by
    calc
      _ ≤ (σ+1) * (n.choose (σ+1) * (f+1)) :=
        Nat.mul_le_mul (Nat.le_succ _) (outside_count N σ f)
      _ = (n.choose (σ+1) * (σ+1)) * (f+1) := by ring
      _ = n.choose σ * ((f+1)*(n-σ)) := by rw [Nat.choose_succ_right_eq]; ring
  have hh := Finset.sum_le_sum (s := choices V σ) (fun C _ => pick_count N C f)
  rw [Finset.sum_add_distrib,Finset.sum_const_nat (m := f+1) (fun _ _ => rfl),choices_card] at hh
  apply (Nat.mul_le_mul_left σ hh).trans
  rw [Nat.mul_add]
  apply (Nat.add_le_add_left hout _).trans
  change σ * (n.choose σ * (f+1)) + n.choose σ * ((f+1) * (n-σ)) ≤ n.choose σ * ((f+1) * n)
  apply le_of_eq
  calc
    _ = n.choose σ * ((f+1) * (σ + (n-σ))) := by ring
    _ = n.choose σ * ((f+1) * n) := by rw [Nat.add_sub_of_le hσ]

/-- Uniform averaging over center sets produces a *single* set with a
simultaneous bound on the total of all attachment counts. -/
theorem select (N : V → Finset V) (hσ : σ ≤ Fintype.card V) (f : Nat) :
    ∃ C : Finset V, C.card = σ ∧
      σ * (∑ x : V, (pick (N x) C f).card) ≤ (f+1) * Fintype.card V ^ 2 := by
  let score (C : Finset V) := ∑ x : V, (pick (N x) C f).card
  have hcard : 0 < (choices V σ).card := by rw [choices_card]; exact Nat.choose_pos hσ
  obtain ⟨C,hC,hmin⟩ := (choices V σ).exists_min_image score (Finset.card_pos.mp hcard)
  refine ⟨C,mem_choices.mp hC,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hcard
  calc
    _ = ∑ _D ∈ choices V σ, σ * score C := by rw [Finset.sum_const_nat (fun _ _ => rfl)]
    _ ≤ ∑ D ∈ choices V σ, σ * score D :=
      Finset.sum_le_sum (fun D hD => Nat.mul_le_mul_left _ (hmin D hD))
    _ = ∑ x : V, σ * (∑ D ∈ choices V σ, (pick (N x) D f).card) := by
      simp only [score,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _x : V, (Fintype.card V).choose σ * ((f+1) * Fintype.card V) :=
      Finset.sum_le_sum (fun x _ => expected (N x) hσ f)
    _ = _ := by
      rw [Finset.sum_const_nat (fun _ _ => rfl),Finset.card_univ,choices_card]
      ring

end RestorableShortestPaths.Cluster
