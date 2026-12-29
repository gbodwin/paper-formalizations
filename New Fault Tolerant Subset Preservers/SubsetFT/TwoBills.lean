import SubsetFT.ChargeSum
namespace SubsetFT.Costs
open Directed Sharp Rect Scale Std Path Path.Plan
variable {n L K k q N : Nat}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {F : Plan n A} {W X S : Hit.V n} {P : Fin n → Fin n → Prop}

def Charges (a K N k q u v : Nat) :=
  u^2 ≤ a*((K*(15*N))^2*q) ∧ v^2 ≤ a*((15*N)^2*k*q)

/-- The two separate estimates with a freely chosen group capacity K
and a blocks, including empty bands. -/
theorem combine {a : Nat} (pk : 0 < K) (lim : S.length < a*K)
    (cases' : ∀ i, ∃ U V, SplitCost F W (part (band F.anc S K) X i) S P K U V) :
    ∃ U V : Edges n, Charges a K W.length S.length X.length U.length V.length ∧
      Handles F X S P (U ++ V) := by
  let f := band F.anc S K
  let B := part f X
  let J := List.range a
  have choose : ∀ i, ∃ p : Edges n × Edges n, SplitCost F W (B i) S P K p.1 p.2 := by
    intro i
    obtain ⟨U,V,h⟩ := cases' i
    exact ⟨(U,V),h⟩
  let U := fun i => (Classical.choose (choose i)).1
  let V := fun i => (Classical.choose (choose i)).2
  have sel : ∀ i, SplitCost F W (B i) S P K (U i) (V i) :=
    fun i => Classical.choose_spec (choose i)
  let L' := fun i => (B i).length
  have sum : (J.map L').sum ≤ X.length := by
    unfold J L' B
    rw [volume]
    exact List.length_filter_le _ _
  have j : J.length = a := List.length_range
  refine ⟨J.flatMap U,J.flatMap V,⟨?_,?_⟩,?_⟩
  · apply Nat.le_trans (cauchy (D := U) (L' := L') (C := (K*(15*W.length))^2) J ?_)
    · rw [j]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sum)
    intro i _
    apply Nat.le_trans (Nat.pow_le_pow_left (sel i).1 _)
    unfold rate
    rw [← Nat.mul_assoc,Nat.mul_pow _ (Nat.sqrt _),Nat.pow_two (Nat.sqrt _)]
    exact Nat.mul_le_mul_left _ (Nat.sqrt_le _)
  · apply Nat.le_trans (cauchy (D := V) (L' := L') (C := (15*W.length)^2*S.length) J ?_)
    · rw [j]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sum)
    intro i _
    apply Nat.le_trans (Nat.pow_le_pow_left (sel i).2.1 _)
    unfold rate
    rw [Nat.mul_pow,Nat.pow_two (Nat.sqrt _),Nat.mul_assoc ((15*W.length)^2),Nat.mul_comm S.length]
    exact Nat.mul_le_mul_left _ (Nat.sqrt_le _)
  intro x hx t ht p
  have hi : f x ∈ J := List.mem_range.mpr ((Nat.div_lt_iff_lt_mul pk).mpr
    (Nat.lt_of_le_of_lt (List.length_filter_le _ _) lim))
  apply growGoal _ ((sel (f x)).2.2 x (List.mem_filter.mpr ⟨hx,by simp⟩) t ht p)
  intro e he
  rcases List.mem_append.mp he with h|h
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,hi,h⟩)
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,hi,h⟩)

theorem estimates {a : Nat} (chain : Chain F X) (nd : S.Nodup) (pk : 0 < K)
    (lim : S.length < a*K) (scope : Scope F W X S P) (fit : X.length ≤ W.length) :
    ∃ U V : Edges n, Charges a K W.length S.length X.length U.length V.length ∧
      Handles F X S P (U ++ V) := by
  apply combine pk lim
  intro i
  let B := part (band F.anc S K) X
  have sub : B i ⊆ X := fun _ h => (List.mem_filter.mp h).1
  exact bandCase (F := F) (X := B i)
      (fun x hx y hy => chain x (sub hx) y (sub hy)) nd pk
      (q := i) (fun _ h => eq_of_beq (List.mem_filter.mp h).2)
      (fun x hx => scope x (sub hx)) (Nat.le_trans (List.length_filter_le _ _) fit)
end SubsetFT.Costs
