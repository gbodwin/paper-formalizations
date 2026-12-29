import LocalError.Pieces

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [Fintype V] {N : Network V} {T : Finset (Sym2 V)}

def Subdivided (N : Network V) (T : Finset (Sym2 V)) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (M : Network W) (U : Finset (Sym2 W))
    (φ : V → W) (F : Finset (Sym2 V) → Finset (Sym2 W)),
    N.Transfer T M U φ F ∧ M.UnitTree U ∧
    Fintype.card W = Fintype.card V + N.extra T ∧
    ∀ g : ℝ → ℕ, (∑ f ∈ U, g (M.w f)) = ∑ e ∈ T, census g (N.w e)

theorem subdivision (hv : N.Valid T) (hc : N.Connected T) : N.Subdivided T := by
  classical
  suffices aux : ∀ k, ∀ (V : Type) [Fintype V] (N : Network V) (T : Finset (Sym2 V)),
      N.extra T = k → N.Valid T → N.Connected T → N.Subdivided T by
    exact aux _ _ _ _ rfl hv hc
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V _ N T he hv hc
    by_cases h : ∀ e ∈ T, N.w e ≤ 1
    · refine ⟨V,inferInstance,N,T,id,id,Transfer.ident N T,⟨hc,h⟩,?_,?_⟩
      · have hz : N.extra T = 0 := sum_eq_zero (fun e hm =>
          Nat.sub_eq_zero_of_le (Nat.ceil_le.mpr (by simpa using h e hm)))
        rw [hz,add_zero]
      · intro g
        exact sum_congr rfl (fun e hm => (censusSmall g (N.pos _) (h e hm)).symm)
    obtain ⟨D,hd,hr⟩ := regularSplit hv h
    have dec := hr.decrease hd
    have hlt : D.net.extra (D.expand T) < k := by omega
    obtain ⟨W,fw,M,U,φ,F,hA,ht,hn,hg⟩ := ih _ hlt _ D.net (D.expand T) rfl
      (D.valid hv) (D.connected hc)
    refine ⟨W,fw,M,U,_,_,(D.transfer hd).trans hA,ht,?_,fun g => (hg g).trans (hr.pieces hd g)⟩
    rw [hn,Fintype.card_option]
    omega

theorem scaledSubdivision [DecidableEq V] (hv : N.Valid T) (hc : N.Connected T)
    (hm : ∀ H, N.Valid H → N.Connected H → N.weight T ≤ N.weight H)
    (hs : N.weight T = (Fintype.card V : ℝ)/2) :
    ∃ (W : Type) (_ : Fintype W) (M : Network W) (U : Finset (Sym2 W))
      (φ : V → W) (F : Finset (Sym2 V) → Finset (Sym2 W)),
    N.Transfer T M U φ F ∧ M.UnitTree U ∧ M.Valid U ∧
    2 * Fintype.card W ≤ 3 * Fintype.card V ∧ M.weight U = N.weight T ∧
    (∀ K, M.Valid K → M.Connected K → M.weight U ≤ M.weight K) ∧
    (∀ g : ℝ → ℕ, (∑ f ∈ U, g (M.w f)) = ∑ e ∈ T, census g (N.w e)) ∧
    (∀ H, N.Valid H → T ⊆ H → ∀ P c, N.Spans P H c ↔
      ∀ z ∈ P, ∀ p : N.G.Walk z.1 z.2, N.Short p →
        M.Route (F H) (φ z.1) (φ z.2) (N.cost p + c*N.peak p)) := by
  obtain ⟨W,fw,M,U,φ,F,hA,ht,hn,hg⟩ := subdivision hv hc
  obtain ⟨hv',_,hw,hmin⟩ := hA.minimum hv hc hm
  refine ⟨W,fw,M,U,φ,F,hA,ht,hv',?_,hw,hmin,hg,fun _ h h' => hA.originalError h h'⟩
  rw [hn]
  have h : 2*N.extra T ≤ Fintype.card V := by
    exact_mod_cast (show 2*(N.extra T : ℝ) ≤ Fintype.card V by linarith [N.extraBound T])
  omega

end LocalError.Network
