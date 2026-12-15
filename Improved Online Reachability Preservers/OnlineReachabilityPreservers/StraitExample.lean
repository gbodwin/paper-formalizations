import OnlineReachabilityPreservers.StraitStar

/-! A star with distinct ordered rows satisfies the diameter condition.
Even two routes across opposite groups of spokes must share the hub. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator.Star
open Finset

theorem one_hub {p : ℕ} {S T : Finset (Fin p × Fin (p+1))}
    (different : ∀ x ∈ S, ∀ y ∈ T, x.1 ≠ y.1) {d : ℕ}
    {F : Finset (Finset (Fin (p+1)) × Finset (Fin p))}
    (pack : Packed (pieceIncidences (rows p) univ) S T d F) : F.card ≤ 1 := by
  have hub (f) (hf : f ∈ F) : 0 ∈ f.1 := by
    obtain ⟨x,hx,y,hy,l,_,route⟩ := pack.1 f hf
    exact by_contra fun miss => different x hx y hy (same_path route miss)
  apply card_le_one.mpr
  intro a ha b hb
  by_contra ne
  exact disjoint_left.mp (pack.2 ha hb ne).1 (hub a ha) (hub b hb)

theorem few (m : ℕ) (sizeBound : routeBudget ((m+m)*2) ≤ m+m) :
    ¬ ManyRoutes (rows (m+m)) := by
  let p := m+m
  let L := fun i : Fin m => (i.castAdd m,(0 : Fin (p+1)))
  let R := fun i : Fin m => (Fin.natAdd m i,(0 : Fin (p+1)))
  let S := univ.image L
  let T := univ.image R
  have different : ∀ x ∈ S, ∀ y ∈ T, x.1 ≠ y.1 := by
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    intro eq
    have bad := congrArg Fin.val eq
    simp [L,R] at bad
    omega
  have apart : Disjoint S T := disjoint_left.mpr fun x hx hy => different x hx x hy rfl
  have center (i : Fin p) : (i,0) ∈ pieceIncidences (rows p) univ :=
    mem_pieceIncidences.mpr ⟨mem_univ _,by simp [rows]⟩
  have sl : S ⊆ pieceIncidences (rows p) univ := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact center _
  have tr : T ⊆ pieceIncidences (rows p) univ := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact center _
  have sc : S.card = m := by
    rw [show S = univ.image L from rfl,card_image_of_injective _ (by
      intro i j eq; simpa [L] using eq : Function.Injective L)]
    simp
  have tc : T.card = m := by
    rw [show T = univ.image R from rfl,card_image_of_injective _ (by
      intro i j eq; simpa [R] using eq : Function.Injective R)]
    simp
  intro many
  obtain ⟨F,routes,sz⟩ := many S sl T tr apart (by rw [size,sc]; omega)
    (by rw [size,tc]; omega) 1 (by rw [size,one_mul]; omega)
  have le := one_hub different routes
  omega

theorem separation (k : ℕ) :
    ∃ n p, ∃ A : Family n p, LiteralHalf k A ∧ Short A ∧ ¬ ManyRoutes A := by
  let m := 2^31
  refine ⟨_,_,rows (m+m),literal _ _,short (by unfold m; positivity),few m ?_⟩
  rw [show (m+m)*2 = 2^33 by norm_num [m]]
  unfold routeBudget divisor
  rw [Nat.log_pow (by decide : 1 < 2)]
  norm_num [m]

end OnlineReachabilityPreservers.Comparison.Separator.Star
