import RestorableShortestPaths.CoreAttachment

/-!
# Explicit probability and size parameters for one failure

Use d, the next power of two strictly above floor(sqrt n)+1, as the
sampling denominator. Each local draw is a fixed-width uniform word.
The sample and edge draws are combined in their finite product space.
-/

namespace RestorableShortestPaths.Distributed.Sample

variable {n m d k M c : Nat}

def groups (n : Nat) := n.sqrt+1
def denominator (n : Nat) := 2^((groups n).log2+1)
def blocks (n c : Nat) := (c+4)*(n.log2+1)

theorem groups_lower (n : Nat) : n ≤ groups n * groups n := (Nat.lt_succ_sqrt n).le

theorem groups_upper (hn : 2 ≤ n) : groups n ≤ n := by
  have h : n < n*n := by nlinarith
  exact Nat.sqrt_lt.mpr h

theorem groups_square (hn : 2 ≤ n) : (groups n)^2 ≤ 4*n := by
  have h := Nat.sqrt_pos.mpr (show 0 < n by omega)
  have h₁ : groups n ≤ 2*n.sqrt := by unfold groups;omega
  calc
    _ ≤ (2*n.sqrt)^2 := Nat.pow_le_pow_left h₁ _
    _ = 4*(n.sqrt*n.sqrt) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le n)

theorem denominator_range (n : Nat) :
    groups n < denominator n ∧ denominator n ≤ 2*groups n := by
  refine ⟨Nat.lt_log2_self,?_⟩
  rw [denominator,Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.succ_ne_zero _))

theorem probability_scale (hn : 2 ≤ n) (c : Nat) :
    (groups n + n*(1+1))*n^(c+1) ≤ 2^(blocks n c) := by
  have hm := groups_upper hn
  have h : groups n + n*(1+1) ≤ n^3 := by
    have h₁ : 3 ≤ n*n := by nlinarith
    calc
      _ ≤ n*3 := by omega
      _ ≤ n*(n*n) := Nat.mul_le_mul_left _ h₁
      _ = n^3 := by ring
  apply (Nat.mul_le_mul_right _ h).trans
  rw [← Nat.pow_add,show 3+(c+1) = c+4 by omega,blocks,Nat.mul_comm (c+4),Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _

theorem center_failure (G : Graph (Fin n)) (hn : 2 ≤ n) (c : Nat) :
    let d := denominator n
    let bad := fun a : Mask n d => ¬ Enough G 1 d (blocks n c) (groups n) (centers a)
    ∀ [DecidablePred bad], (Finset.univ.filter bad).card * n^(c+1) ≤ d^n := by
  intro d bad hdec
  have hd : 2 ≤ d := (Nat.succ_le_succ (show 1 ≤ groups n from Nat.succ_pos _)).trans (denominator_range n).1
  have hm : n ≤ groups n*d := (groups_lower n).trans
    (Nat.mul_le_mul_left _ (denominator_range n).1.le)
  have hb := @sample_tail n d (groups n) G hd hm 1 (blocks n c) hdec
  let F := (Finset.univ.filter bad).card
  let z := groups n + n*(1+1)
  have hz : 0 < z := by unfold z groups;omega
  apply Nat.le_of_mul_le_mul_left _ hz
  calc
    _ = F * (z*n^(c+1)) := by rw [Nat.mul_left_comm]
    _ ≤ F * 2^(blocks n c) := Nat.mul_le_mul_left _ (probability_scale hn c)
    _ ≤ z*d^n := hb

/-- Product bound with a factor n of slack for the two failure modes. -/
theorem combine {α β : Type*} [Fintype α] [Fintype β] (hn : 2 ≤ n)
    {A : Finset α} {B : Finset β} {C : Finset (α × β)}
    (ha : A.card*n^(c+1) ≤ Fintype.card α) (hb : B.card*n^(c+1) ≤ Fintype.card β)
    (hs : ∀ z ∈ C, z.1 ∈ A ∨ z.2 ∈ B) :
    C.card*n^c ≤ Fintype.card α * Fintype.card β := by
  classical
  have hsub : C ⊆ (A ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ B) := by
    intro z hz
    simpa using hs z hz
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_product,Finset.card_product,Finset.card_univ,Finset.card_univ] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
  calc
    _ = C.card*n^(c+1) := by rw [Nat.pow_succ,Nat.mul_assoc]
    _ ≤ (A.card*Fintype.card β + Fintype.card α*B.card)*n^(c+1) :=
      Nat.mul_le_mul_right _ h
    _ = A.card*n^(c+1)*Fintype.card β + Fintype.card α*(B.card*n^(c+1)) := by ring
    _ ≤ Fintype.card α*Fintype.card β + Fintype.card α*Fintype.card β :=
      Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_left _ hb)
    _ = Fintype.card α*Fintype.card β*2 := (Nat.mul_two _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hn

theorem spanner_size (hn : 2 ≤ n) {a : Nat}
    (h : a ≤ (groups n*k)*n + n*((1+1)*(denominator n*k)+groups n*k)) :
    a^2 ≤ (12*k)^2*n^3 := by
  have hd := Nat.mul_le_mul_right k (denominator_range n).2
  have h₁ : a ≤ 6*n*groups n*k := by
    apply h.trans
    calc
      _ ≤ (groups n*k)*n + n*((1+1)*(2*groups n*k)+groups n*k) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.mul_le_mul_left _ hd) _)) _
      _ = _ := by ring
  calc
    _ ≤ (6*n*groups n*k)^2 := Nat.pow_le_pow_left h₁ _
    _ = (6*n*k)^2*(groups n)^2 := by ring
    _ ≤ (6*n*k)^2*(4*n) := Nat.mul_le_mul_left _ (groups_square hn)
    _ = _ := by ring

end RestorableShortestPaths.Distributed.Sample
