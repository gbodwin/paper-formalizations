import LocalError.Collapse

namespace LocalError.Network.Transfer
open SimpleGraph Finset
variable {V W X : Type} [Fintype V] [Fintype W]
  [Fintype X] {N : Network V} {M : Network W} {L : Network X}
  {T H : Finset (Sym2 V)} {U : Finset (Sym2 W)} {Z : Finset (Sym2 X)}
  {φ : V → W} {ψ : W → X} {F : Finset (Sym2 V) → Finset (Sym2 W)}
  {J : Finset (Sym2 W) → Finset (Sym2 X)}

theorem ident (N : Network V) (T : Finset (Sym2 V)) : N.Transfer T N T id id := by
  classical
  refine ⟨Function.injective_id,rfl,fun _ _ h => h,fun _ h => h,fun _ h => h,
    fun _ _ => rfl,fun _ _ _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,?_,fun _ _ p _ hp => ⟨p,rfl,hp⟩,?_⟩
  · intro K
    refine ⟨K.filter (fun e => e ∈ N.G.edgeSet),fun _ h => (mem_filter.mp h).2,
      N.weight_mono (filter_subset _ _),?_⟩
    rintro s t r ⟨p,hp,hw⟩
    exact ⟨p,fun e he => mem_filter.mpr ⟨hp e he,p.edges_subset_edgeSet he⟩,hw⟩
  · intro e _
    induction e using Sym2.ind with | _ x y => exact ⟨rfl,fun _ => Iff.rfl⟩

theorem trans (A : N.Transfer T M U φ F) (B : M.Transfer U L Z ψ J) :
    N.Transfer T L Z (ψ ∘ φ) (J ∘ F) := by
  have hu {H} (h : T ⊆ H) : U ⊆ F H := A.seed ▸ A.mono _ _ h
  refine ⟨B.inj.comp A.inj,by simp [A.seed,B.seed],fun _ _ h => B.mono _ _ (A.mono _ _ h),
    fun _ h => B.valid _ (A.valid _ h),fun _ h => B.conn _ (A.conn _ h),
    fun _ h => (B.cost _ (hu h)).trans (A.cost _ h),
    fun _ h s t r => (B.metric _ (hu h) _ _ _).trans (A.metric _ h s t r),
    fun s t r => (B.host _ _ _).trans (A.host s t r),?_,?_,?_⟩
  · intro K
    obtain ⟨I,_,hi,hr⟩ := B.project K
    obtain ⟨H,hv,hh,hq⟩ := A.project I
    exact ⟨H,hv,hh.trans hi,fun s t r h => hq s t r (hr _ _ _ h)⟩
  · intro s t p w hp
    obtain ⟨q,hq,hw⟩ := A.lift _ _ p w hp
    obtain ⟨l,hl,hb⟩ := B.lift _ _ q w hw
    exact ⟨l,hl.trans hq,hb⟩
  · intro e he
    obtain ⟨hw,hm⟩ := A.old e he
    have hu' : e.map φ ∉ U := by rw [← A.seed,hm]; exact he
    obtain ⟨hw',hm'⟩ := B.old _ hu'
    rw [show e.map (ψ ∘ φ) = (e.map φ).map ψ by induction e using Sym2.ind with | _ x y => rfl]
    exact ⟨hw'.trans hw,fun H => (hm' _).trans (hm H)⟩

theorem minimum (A : N.Transfer T M U φ F) (hv : N.Valid T) (hc : N.Connected T)
    (hm : ∀ H, N.Valid H → N.Connected H → N.weight T ≤ N.weight H) :
    M.Valid U ∧ M.Connected U ∧ M.weight U = N.weight T ∧
    ∀ K, M.Valid K → M.Connected K → M.weight U ≤ M.weight K := by
  rw [← A.seed]
  refine ⟨A.valid T hv,A.conn T hc,A.cost _ (Subset.refl _),?_⟩
  intro K _ hk
  obtain ⟨H,hv',hw,h⟩ := A.project K
  rw [A.cost _ (Subset.refl _)]
  apply (hm H hv' _).trans hw
  intro s t
  obtain ⟨p,hp⟩ := hk (φ s) (φ t)
  obtain ⟨q,hq,_⟩ := h s t _ ⟨p,hp,le_rfl⟩
  exact ⟨q,hq⟩

theorem short (A : N.Transfer T M U φ F) {s t : V} (p : N.G.Walk s t) (hp : N.Short p) :
    ∃ q : M.G.Walk (φ s) (φ t), M.Short q ∧ M.cost q = N.cost p := by
  obtain ⟨q,_,hq⟩ := (A.host s t _).mpr ⟨p,fun _ _ => mem_univ _,le_rfl⟩
  have h (a : M.G.Walk (φ s) (φ t)) : N.cost p ≤ M.cost a := by
    obtain ⟨b,_,hb⟩ := (A.host s t _).mp ⟨a,fun _ _ => mem_univ _,le_rfl⟩
    exact (hp b).trans hb
  exact ⟨q,fun a => hq.trans (h a),le_antisymm hq (h q)⟩

theorem originalError [DecidableEq V] (A : N.Transfer T M U φ F) (hv : N.Valid H) (ht : T ⊆ H)
    (P : Finset (V × V)) (c : ℝ) :
    N.Spans P H c ↔ ∀ z ∈ P, ∀ p : N.G.Walk z.1 z.2, N.Short p →
      M.Route (F H) (φ z.1) (φ z.2) (N.cost p + c*N.peak p) := by
  exact ⟨fun h z hz p hp => (A.metric H ht _ _ _).mpr (h.2 z hz p hp),
    fun h => ⟨hv,fun z hz p hp => (A.metric H ht _ _ _).mp (h z hz p hp)⟩⟩
end LocalError.Network.Transfer
