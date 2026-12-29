import PathDiscrepancy.PlanarTables

/-! The original lattice needs no retained crossing sites. Use the same
energy calculation on the original vertex image alone to recover the
stronger denominator for unrestricted graphs and Appendix B. -/
namespace PathDiscrepancy.Grid
open Finset Ordered
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {K : Finset (Site C)} {E : Finset Edge} {ψ : ℕ → R}
variable {I : Type*} {P : Finset I} {n B : ℕ} {paths : I → List Node}

theorem original_tables {S : Finset Node} {loc : Node → Site C}
    (draw : placed ψ S loc) (sub : S.image loc ⊆ K)
    (conn : ∀ u ∈ K, ∀ v ∈ K, Reach (compressed E ψ K) u v)
    (inside : ∀ i ∈ P, (paths i).toFinset ⊆ S)
    (rows : ∀ i ∈ P, ∃ b s t, route (step S E ψ b) s t (paths i))
    (hard : lowerWitness P S (fun i => (paths i).toFinset) n B) :
    BaseTable R (links E ψ K) (index K) n B ∧
    SplitTable R (links E ψ K) (index K) n B := by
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
  have ends : ∀ u v, compressed E ψ K u v → v ∈ K :=
    fun u v e => ((suppression E ψ K 0).ends u v e).2
  refine Domain.tables _ level link_iff ends pos (tariff_symm W) conn Q ?_ bad
  intro i hi
  obtain ⟨s,t,h,_,k,r⟩ := hQ i hi
  exact ⟨s,t,h,k,r⟩


theorem Input.raw (ext : LarsenTrace.{0,0}) (h : Input R 1048576 2 n)
    (layers : 1 < h.L) (unit : 1 ≤ h.D) :
    ∃ (C : Finset R) (K : Finset (Site C)) (G : Finset (K × K)) (l : K → ℕ),
      K.card = h.L*h.m ∧
      BaseTable R G l K.card (2^68*h.g^2) ∧
      SplitTable R G l (2*K.card) (2*(2^68*h.g^2)) := by
  let S := nodes h.L h.m
  let E := lattice h.L h.m h.D
  obtain ⟨C,loc,_,draw,_,_,_⟩ := make_drawing h.ψ S 0 ∅ (by simp)
  let K := S.image loc
  have card : K.card = h.L*h.m := (card_image_of_injOn draw.inj).trans (count_nodes _ _)
  have conn : ∀ u ∈ K, ∀ v ∈ K, Reach (compressed E h.ψ K) u v := by
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact ((draw.originals (Subset.refl _) layers unit x hx).turn undirected).trans
      (draw.originals (Subset.refl _) layers unit y hy)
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
  obtain ⟨base,split⟩ := original_tables draw (Subset.refl _) conn h.layered.inside h.routes hard
  exact ⟨C,K,_,_,card,base,split.double⟩

theorem raw_family (ext : LarsenTrace.{0,0}) (sampling : Sampling R) (n : ℕ) :
    ∃ (C : Finset R) (K : Finset (Site C)) (G : Finset (K × K)) (l : K → ℕ) (g : ℕ),
      n ≤ K.card ∧ 1 ≤ g ∧ 2^(g-1) ≤ K.card ∧
      BaseTable R G l K.card (2^68*g^2) ∧ SplitTable R G l (2*K.card) (2*(2^68*g^2)) := by
  obtain ⟨k,hk,⟨s⟩⟩ := sampling (max 32 n)
  have large : 32 ≤ k := by omega
  have size : n ≤ Dyadic.total k :=
    (show n ≤ k by omega).trans ((Nat.lt_two_pow_self).le.trans (Dyadic.logs large).1)
  obtain ⟨h,hl,hd⟩ := Dyadic.sample_input large s size
  obtain ⟨C,K,G,l,card,base,split⟩ := h.raw ext hl hd
  exact ⟨C,K,G,l,h.g,card.symm ▸ h.big,h.gp,card.symm ▸ h.log,base,split⟩

end PathDiscrepancy.Grid
