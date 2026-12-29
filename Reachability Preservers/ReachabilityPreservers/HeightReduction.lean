import ReachabilityPreservers.SparseLevels
namespace ReachabilityPreservers.MDGC
open Finset Density Search
variable {V : Type*} [LinearOrder V] [Fintype V] {G A P : Graph V} {d : Bool} {s : V}
    {W : Finset V} {h k D : ℕ}

theorem tower (hk : 0 < k) (link : ∀ u v i, v ∈ layer A u i →
      (if d then v ∈ layer G u i else u ∈ layer G v i))
    (sub : W ⊆ fromNode A s) (full : radius A ≤ k^h*D)
    (scale : 0 < D) (size : W.card*D ≤ 2*(A.card+1))
    (last : radius A ≤ D → ∀ v ∈ W, v = s) :
    Short G d h s (fun w => w ∈ W) (h*(2*(A.card+1)*k)) := by
  induction h generalizing D W with
  | zero => exact last (by simpa using full)
  | succ i ih =>
    let L := min (radius A) (k*D)
    have l : L ≤ radius A := min_le_left _ _
    have n : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
    have p : 0 < L := by unfold L radius; positivity
    obtain ⟨S,m,y,z,g⟩ := sparse A s p l
    have a : radius A ≤ k^i*L := by
      rw [pow_succ,mul_assoc] at full
      rcases le_total (radius A) (k*D) with b|b
      · rw [show L = _ from min_eq_left b]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      rw [show L = _ from min_eq_right b]
      exact full
    have t := ih m a p y (fun e => z (le_antisymm l e))
    let budget := 2*(A.card+1)*k - W.card*L
    have b : W.card*L ≤ 2*(A.card+1)*k := by
      apply (Nat.mul_le_mul_left W.card (show L ≤ k*D from min_le_right _ _)).trans
      rw [mul_comm k D,← mul_assoc]
      exact Nat.mul_le_mul_right _ size
    have pad : ∀ {T : V → Prop} {B : ℕ} {j : ℕ}, Short G d j s T B → Short G d j s T (B+budget) := by
      intro T B j m
      cases j with
      | zero => exact m
      | succ j =>
        obtain ⟨U,c,l,x,o⟩ := m
        exact ⟨U,c,l.trans (Nat.le_add_right _ _),x,o⟩
    have e := graft (pad t) W (l.trans (min_le_left _ _)) (by
      intro w r
      obtain ⟨v,x,f⟩ := g w ((from_spec _ _ _).mp (sub r))
      exact ⟨v,x,link _ _ _ f⟩)
    rw [add_assoc,show budget+W.card*L = _ from Nat.sub_add_cancel b] at e
    rw [Nat.succ_mul]
    exact e

theorem height_bound (hn : 2 ≤ Fintype.card V) (hk : 0 < k) (l : Fintype.card V ≤ k^h)
    (G P : Graph V) : Height G P h (8*h*k) := by
  intro Q sub s A a live
  have viaRoot : ∀ p ∈ fans A Q s, Reach A p.1 s ∧ Reach A s p.2 := by
    intro p m
    have x := (mem_filter.mp m).2
    rw [middle_eq] at x
    exact mem_via.mp x
  have pos : 0 < A.card := by
    obtain ⟨p,m⟩ := card_pos.mp live
    have r := (viaRoot p m).1.trans (viaRoot p m).2
    have neq := (mem_filter.mp (sub (mem_filter.mp m).1)).2
    by_contra! e
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero e)] at r
    have x : ∀ {v w : V}, Reach ∅ v w → v = w := by
      intro v w r
      cases r with
      | refl => rfl
      | tail _ b => exact (notMem_empty _ b).elim
    exact neq (x r)
  have rev_eq : (rev A).card = A.card := card_image_of_injective _ Prod.swap_injective
  have side {B : Graph V} {W : Finset V} {d : Bool} (e : B.card = A.card)
      (link : ∀ u v i, v ∈ layer B u i →
        (if d then v ∈ layer G u i else u ∈ layer G v i))
      (m : W ⊆ fromNode B s) : Short G d h s (fun w => w ∈ W) (h*(2*(B.card+1)*k)) := by
    refine tower (D := 1) hk link m ?_ (by decide) ?_ ?_
    · rw [mul_one]; exact (min_le_left _ _).trans l
    · rw [mul_one]
      have z := (card_le_card m).trans (reach_size _ _)
      omega
    unfold radius
    omega
  refine ⟨_,_,?_,side rev_eq (fun _ _ _ m => layer_sub a _ _ (flip_layer m)) ?_,
    side rfl (fun _ _ _ m => layer_sub a _ _ m) ?_⟩
  · rw [rev_eq]
    calc
      _ = 4*h*k*(A.card+1) := by ring
      _ ≤ 4*h*k*(2*A.card) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  · intro v m
    obtain ⟨p,x,rfl⟩ := mem_image.mp m
    exact (from_spec _ _ _).mpr (flipReach (viaRoot p x).1)
  intro v m
  obtain ⟨p,x,rfl⟩ := mem_image.mp m
  exact (from_spec _ _ _).mpr (viaRoot p x).2
end ReachabilityPreservers.MDGC
