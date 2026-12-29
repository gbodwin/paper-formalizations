import BodwinFlics.Survival
import BodwinFlics.Statements
/-! §2.1. An independent fair bit at each node. Toggling one endpoint
shows directly that at most half of the assignments lose any given edge. -/
namespace BodwinFlics
open SimpleGraph VFTSpanners Finset
attribute [local instance] Classical.propDecidable
variable {V : Type*} {G : SimpleGraph V}

def TwoColored (G : SimpleGraph V) (b : V → Bool) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → b u ≠ b v

theorem same_side {b : V → Bool} (hb : TwoColored G b) {u v : V} (p : G.Walk u v) :
    b u = b v ↔ p.length % 2 = 0 := by
  induction p with
  | nil => simp
  | @cons u v w h q ih =>
    have hn := hb h
    rw [Walk.length_cons]
    have hx : b u = b w ↔ b v ≠ b w := by
      revert hn
      cases b u <;> cases b v <;> cases b w <;> decide
    rw [hx,ne_eq,ih]
    omega

theorem even_girth {b : V → Bool} (hb : TwoColored G b) {r : ℕ}
    (hg : HighGirth G (2*r)) : HighGirth G (2*r+1) := by
  intro u p hp
  have h := hg u p hp
  have hh := (same_side hb p).mp rfl
  omega

def cutGraph (G : SimpleGraph V) (b : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ b u ≠ b v
  symm := ⟨by intro _ _ h; exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

def monochrome (b : V → Bool) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v => b u = b v,fun _ _ => propext eq_comm⟩

variable [Fintype V] [DecidableEq V]
noncomputable def sameColor (e : Sym2 V) : Finset (V → Bool) :=
  univ.filter (fun b => monochrome b e)

def flipAt (v : V) (b : V → Bool) : V → Bool :=
  fun w => if w = v then !(b w) else b w

omit [Fintype V] in
theorem flip_involutive (v : V) : Function.Involutive (flipAt v) := by
  intro b
  funext w
  by_cases h : w = v <;> simp [flipAt,h]

theorem color_count (G : SimpleGraph V) (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    2 * (sameColor e).card ≤ Fintype.card (V → Bool) := by
  revert he
  refine Sym2.inductionOn e ?_
  intro u v he
  have h : G.Adj u v := (mem_edgeSet G).mp (mem_edgeFinset.mp he)
  have hh : (sameColor s(u,v)).card ≤ (univ \ sameColor s(u,v)).card := by
    apply card_le_card_of_injOn (flipAt u) _ (flip_involutive u).injective.injOn
    intro b hb
    have heq : b u = b v := (mem_filter.mp hb).2
    refine mem_sdiff.mpr ⟨mem_univ _,fun hbad => ?_⟩
    have hne : flipAt u b u = flipAt u b v := (mem_filter.mp hbad).2
    simp [flipAt,h.ne.symm,heq] at hne
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at hh
  omega

theorem dense_cut (G : SimpleGraph V) {r : ℕ} (hg : HighGirth G (2*r)) :
    ∃ H : SimpleGraph V, (∃ b, TwoColored H b) ∧ HighGirth H (2*r+1) ∧
      G.edgeFinset.card ≤ 2 * H.edgeFinset.card := by
  let bad : ↥G.edgeFinset → Finset (V → Bool) := fun e => sameColor e.val
  obtain ⟨b,hb⟩ := some_good_assignment bad (fun e => color_count G e.val e.property)
  have hcol : TwoColored (cutGraph G b) b := fun _ _ h => h.2
  refine ⟨cutGraph G b,⟨b,hcol⟩,even_girth hcol ?_,?_⟩
  · have hle : cutGraph G b ≤ G := fun _ _ h => h.1
    intro a p hp
    simpa using hg _ _ (hp.mapLe hle)
  · have hc : (univ \ deleted bad b).card ≤ (cutGraph G b).edgeFinset.card := by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro e he
      have hn : ¬ monochrome b e.val :=
        fun hm => (mem_sdiff.mp he).2 (mem_filter.mpr
          ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hm⟩⟩)
      have hm := e.property
      generalize e.val = z at hn hm ⊢
      revert hm hn
      refine Sym2.inductionOn z ?_
      intro u v h₂ h₁
      exact mem_edgeFinset.mpr ((mem_edgeSet _).mpr
        ⟨(mem_edgeSet _).mp (mem_edgeFinset.mp h₁),h₂⟩)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_coe] at hc
    rw [Fintype.card_coe] at hb
    omega

end BodwinFlics
