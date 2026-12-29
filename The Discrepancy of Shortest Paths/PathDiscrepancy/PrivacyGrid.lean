import PathDiscrepancy.Obstruction

/-! The actual shifted lattice is the source of both privacy lower bounds. -/
namespace PathDiscrepancy.Grid
open Finset Ordered
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {K : Finset (Site C)} {E : Finset Edge} {ψ : ℕ → R}
variable {I : Type*} {P : Finset I} {n B : ℕ} {paths : I → List Node}

variable {Ω : Type*}
theorem original_obstruction {S : Finset Node} {loc : Node → Site C}
    (draw : placed ψ S loc) (sub : S.image loc ⊆ K)
    (diff : ∃ u v : K, level u.val ≠ level v.val)
    (inside : ∀ i ∈ P, (paths i).toFinset ⊆ S)
    (rows : ∀ i ∈ P, ∃ b s t, route (step S E ψ b) s t (paths i))
    (hard : lowerWitness P S (fun i => (paths i).toFinset) n B) :
    Obstruction (Ω := Ω) R (index K) n B := by
  have source : ∀ i ∈ P, ∃ b s t, s ∈ S.image loc ∧
      route (sourceStep (S.image loc) E ψ b) s t ((paths i).map loc) := by
    intro i hi
    obtain ⟨b,s,t,h⟩ := rows i hi
    have hs : s ∈ paths i := by
      obtain ⟨p,e⟩ := List.head?_eq_some_iff.mp h.1
      rw [e]
      simp
    refine ⟨b,loc s,loc t,mem_image_of_mem _ (inside _ hi (List.mem_toFinset.mpr hs)),?_,?_,?_⟩
    · rw [List.head?_map,h.1]; rfl
    · rw [List.getLast?_map,h.2.1]; rfl
    exact (List.isChain_map _).mpr (h.2.2.imp (fun {_ _} e => draw.step e))
  obtain ⟨W,Q,_,pos,hQ,bad⟩ :=
    family P (fun i => (paths i).map loc) draw.integral sub source (move_columns draw inside hard)
  refine Domain.obstruction _ level link_iff pos (tariff_symm W) diff Q ?_ bad
  intro i hi
  obtain ⟨s,t,h,_,k,r⟩ := hQ i hi
  exact ⟨s,t,h,k,r⟩


theorem Input.obstruction (ext : LarsenTrace.{0,0}) (h : Input R 1048576 2 n)
    (layers : 1 < h.L) :
    ∃ (C : Finset R) (K : Finset (Site C)),
      K.card = h.L*h.m ∧
      Obstruction (Ω := Ω) R (index K) K.card (2^68*h.g^2) := by
  let S := nodes h.L h.m
  obtain ⟨C,loc,_,draw,_,_,_⟩ := make_drawing h.ψ S 0 ∅ (by simp)
  let K := S.image loc
  have card : K.card = h.L*h.m := (card_image_of_injOn draw.inj).trans (count_nodes _ _)
  have diff : ∃ u v : K, level u.val ≠ level v.val := by
    obtain ⟨i,hi⟩ := card_pos.mp h.pos
    have pos := h.starts i hi
    have z : (0,0) ∈ S := mem_nodes.mpr ⟨h.len,by dsimp; omega⟩
    have o : (1,0) ∈ S := mem_nodes.mpr ⟨layers,by dsimp; omega⟩
    have l : (loc (0,0)).1.val = (0:ℕ) := congrArg (@Prod.fst R R) (draw _ z)
    have r : (loc (1,0)).1.val = (1:ℕ) := congrArg (@Prod.fst R R) (draw _ o)
    refine ⟨⟨_,mem_image_of_mem _ z⟩,⟨_,mem_image_of_mem _ o⟩,?_⟩
    exact (rank_strict (loc (0,0)).1.property
      (show (loc (0,0)).1.val < (loc (1,0)).1.val by simp [l,r])).ne
  have old := layered_five_one ext h.layered h.k 2 h.F h.size
    (by rw [count_nodes]; exact h.many) (by rw [count_nodes]; exact h.degree)
    (by rw [count_nodes]; exact h.scale) h.pos h.len
  have cap : h.F^2 * (24*(2+2))^4 ≤ 2^68*h.g^2 := by
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.layers 2)).trans
    rw [mul_pow,show (1048576:ℕ)^2 * h.g^2 * (24*(2+2))^4 =
      (1048576^2 * (24*(2+2))^4)*h.g^2 by ring]
    exact Nat.mul_le_mul_right _ (by decide)
  have hard : lowerWitness h.P S (rows h.L h.j h.f) K.card (2^68*h.g^2) := by
    obtain ⟨Y,sub,bad⟩ := old
    refine ⟨Y,sub,fun c => ?_⟩
    obtain ⟨i,hi,lb⟩ := bad c
    rw [count_nodes] at lb
    rw [card]
    exact ⟨i,hi,lb.trans (Nat.mul_le_mul_right _ cap)⟩
  exact ⟨C,K,card,original_obstruction draw (Subset.refl _) diff h.layered.inside h.routes hard⟩

theorem privacy_family (ext : LarsenTrace.{0,0}) (sampling : Sampling R) (n : ℕ) :
    ∃ (C : Finset R) (K : Finset (Site C)) (g : ℕ),
      n ≤ K.card ∧ 1 ≤ g ∧ 2^(g-1) ≤ K.card ∧
      Obstruction (Ω := Ω) R (index K) K.card (2^68*g^2) := by
  obtain ⟨k,hk,⟨s⟩⟩ := sampling (max 32 n)
  have large : 32 ≤ k := by omega
  have size : n ≤ Dyadic.total k :=
    (show n ≤ k by omega).trans ((Nat.lt_two_pow_self).le.trans (Dyadic.logs large).1)
  obtain ⟨h,hl,_⟩ := Dyadic.sample_input large s size
  obtain ⟨C,K,card,bad⟩ := h.obstruction (Ω := Ω) ext hl
  exact ⟨C,K,h.g,card.symm ▸ h.big,h.gp,card.symm ▸ h.log,bad⟩

end PathDiscrepancy.Grid
