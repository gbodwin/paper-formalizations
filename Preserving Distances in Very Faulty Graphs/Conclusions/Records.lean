import VeryFaulty.Bridge

namespace VeryFaulty.Weighted.Records
open Finset
variable {V A : Type}

/-- A tagged scalar represents either a finite distance or infinity. -/
def accepts (x : Option ℝ) (r : ℝ) : Prop := ∃ d, x = some d ∧ d ≤ r

theorem scalar [Fintype V] {e : V → V → A} {G : Finset A}
    {w : A → ℝ} (hw : ∀ z ∈ G, 0 ≤ w z) (s t : V) :
    ∃ x : Option ℝ, ∀ r, accepts x r ↔ Within e G w s t r := by
  by_cases h : ∃ a, Route e G w s t a
  · obtain ⟨a,p⟩ := h
    obtain ⟨d,q,opt⟩ := shortest hw p
    refine ⟨some (ofLex d).1,?_⟩
    intro r
    constructor
    · rintro ⟨b,eq,le⟩
      exact ⟨d,q,(Option.some.inj eq).le.trans le⟩
    · rintro ⟨b,u,le⟩
      exact ⟨_,rfl,(project (opt u)).trans le⟩
  · exact ⟨none,fun _ => ⟨fun ⟨_,bad,_⟩ => by contradiction,
      fun ⟨_,p,_⟩ => (h ⟨_,p⟩).elim⟩⟩

structure Store (A : Type) where
  base : Option ℝ
  names : Finset A
  answer : ↥names → Option ℝ

/-- The threshold decoder uses only the stored names and values. -/
def decode (S : Store A) (F : Finset A) (r : ℝ) : Prop :=
  (Disjoint S.names F ∧ accepts S.base r) ∨
    ∃ i : ↥S.names, i.val ∈ F ∧ accepts (S.answer i) r

/-- v1 L143–144. At most n tagged distance values and fewer than n
edge names for a fixed pair and one fault, in either direction model. -/
theorem one_fault [Fintype V] [DecidableEq A] (e : V → V → A)
    (G : Finset A) (w : A → ℝ) (hw : ∀ z ∈ G, 0 ≤ w z) (s t : V) :
    ∃ S : Store A, S.names ⊆ G ∧ S.names.card + 1 ≤ Fintype.card V ∧
      ∀ F : Finset A, F.card ≤ 1 → ∀ r, decode S F r ↔ Within e (G \ F) w s t r := by
  obtain ⟨T,sub,sz,cover⟩ := tree e G w hw s
  obtain ⟨base,hbase⟩ := scalar (e := e) hw s t
  have ex (i : ↥T) := scalar (e := e) (G := G.erase i.val)
    (w := w) (fun z h => hw z (mem_erase.mp h).2) s t
  choose a ha using ex
  refine ⟨⟨base,T,a⟩,sub,sz,?_⟩
  intro F count r
  have eq (i : ↥T) (hi : i.val ∈ F) : G \ F = G.erase i.val := by
    have h : F = {i.val} := by
      ext j
      exact ⟨fun hj => mem_singleton.mpr (card_le_one.mp count j hj _ hi),
        fun hj => (mem_singleton.mp hj).symm ▸ hi⟩
    rw [h,sdiff_singleton_eq_erase]
  by_cases d : Disjoint T F
  · constructor
    · rintro (⟨_,ok⟩|⟨i,hi,_⟩)
      · obtain ⟨_,p,hp⟩ := (hbase r).mp ok
        obtain ⟨b,q,le⟩ := cover p
        exact ⟨b,q.mono (fun _ h => mem_sdiff.mpr ⟨sub h,disjoint_left.mp d h⟩),
          (project (le p)).trans hp⟩
      · exact (disjoint_left.mp d i.property hi).elim
    · rintro ⟨b,p,hp⟩
      exact .inl ⟨d,(hbase r).mpr ⟨b,p.mono sdiff_subset,hp⟩⟩
  obtain ⟨x,hx,hf⟩ := not_disjoint_iff.mp d
  constructor
  · rintro (⟨bad,_⟩|⟨i,hi,ok⟩)
    · exact (d bad).elim
    · rw [eq i hi]; exact (ha i r).mp ok
  · rw [eq ⟨x,hx⟩ hf]
    exact fun ok => .inr ⟨⟨x,hx⟩,hf,(ha ⟨x,hx⟩ r).mpr ok⟩

end VeryFaulty.Weighted.Records
