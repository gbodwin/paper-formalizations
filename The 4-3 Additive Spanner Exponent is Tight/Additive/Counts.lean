import Additive.Turns
namespace AdditiveLB
open SimpleGraph
variable {V P : Type} {k : ℕ} (B : Base V P k)

private theorem cover_edges {W A : Type} (G : SimpleGraph W) (f : A → Sym2 W)
    (inj : Function.Injective f) (mem : ∀ a, f a ∈ G.edgeSet)
    (onto : ∀ x y, G.Adj x y → ∃ a, f a = s(x,y)) :
    Nat.card G.edgeSet = Nat.card A := by
  let g (a : A) : G.edgeSet := ⟨f a,mem a⟩
  have h : Function.Bijective g := by
    refine ⟨fun _ _ e ↦ inj (congrArg Subtype.val e),?_⟩
    rintro ⟨z,hz⟩
    induction z using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨a,e⟩ := onto x y hz
      exact ⟨a,Subtype.ext e⟩
  exact (Nat.card_congr (Equiv.ofBijective g h)).symm

theorem raw_count : Nat.card (raw B).edgeSet = Nat.card P * k := by
  rw [show Nat.card P * k = Nat.card (P × Fin k) by rw [Nat.card_prod,Nat.card_fin]]
  -- Use the index type directly, without a choice of orientations.
  apply cover_edges _ (fun t : P × Fin k ↦ s(B.pos t.1 t.2,B.pos t.1 (t.2.val+1)))
  · rintro ⟨p,i⟩ ⟨q,j⟩ e
    have u := edge_owner B p q i j i.isLt j.isLt e
    subst q
    rcases Sym2.eq_iff.mp e with ⟨x,y⟩|⟨x,y⟩
    · exact Prod.ext rfl (base_id B p p i j x y).2
    · have t := congrArg (B.rank p) x
      have t' := congrArg (B.rank p) y
      change B.rank p (B.pos p i) = B.rank p (B.pos p (j.val+1)) at t
      change B.rank p (B.pos p (i.val+1)) = B.rank p (B.pos p j) at t'
      rw [B.rank_eq _ _ i.isLt.le,B.rank_eq _ _ j.isLt] at t
      rw [B.rank_eq _ _ i.isLt,B.rank_eq _ _ j.isLt.le] at t'
      omega
  · exact fun t ↦ ⟨t.1,t.2,t.2.isLt,.inl ⟨rfl,rfl⟩⟩
  · rintro _ _ ⟨p,i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨(p,⟨i,hi⟩),rfl⟩
    · exact ⟨(p,⟨i,hi⟩),Sym2.eq_swap⟩

theorem packed_count : Nat.card (packed B).edgeSet =
    2 * (Nat.card P * (k * Nat.card V)) := by
  have t := cover_edges (packed B) (code B) (arc_id B)
    (fun a ↦ ⟨a,Or.inl ⟨rfl,rfl⟩⟩) (by
      rintro _ _ ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ⟨a,rfl⟩
      · exact ⟨a,Sym2.eq_swap⟩)
  rw [t]
  unfold Arc
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod,Nat.card_fin,
    Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool]

theorem packed_sparse [Finite V] [Finite P] :
    Nat.card (packed B).edgeSet ^ 2 ≤ Nat.card (Outer V) ^ 3 := by
  let f : P × Fin k → V × V := fun t ↦ (B.pos t.1 t.2,B.pos t.1 (t.2.val+1))
  have inj : Function.Injective f := by
    rintro ⟨p,i⟩ ⟨q,j⟩ e
    obtain ⟨u,v⟩ := base_id B p q i j (congrArg Prod.fst e) (congrArg Prod.snd e)
    exact Prod.ext u v
  have t := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fin] at t
  unfold Outer
  rw [packed_count,Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool]
  calc
    _ = (2 * (Nat.card P * k) * Nat.card V)^2 := by ring
    _ ≤ (2 * (Nat.card V * Nat.card V) * Nat.card V)^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ t)) _
    _ ≤ _ := by nlinarith [Nat.zero_le (Nat.card V ^ 6)]

end AdditiveLB
