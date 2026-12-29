import Geometry.Layouts
import Consequences.Girth
open SimpleGraph Finset Amplification Final Geometry
open scoped Classical
namespace Consequences
noncomputable section
variable {C D : Type} {a r w F B U : ℕ}

lemma expose (g : Grid C D a r w F B U) (i : Grid.Index D a r w F) :
    Nonempty (Exposure g.core (g.point i.1 0) (g.point i.1 F) (g.embed i)) := by
  obtain ⟨p,hp⟩ := g.walk i.1
  have po := g.pos i.1.1.1
  refine ⟨⟨g.height i.1.1.1,g.M i.1.1.1,by omega,{x | (g.color i).side x},?_,?_,p,?_,
    fun x y h => (g.valid i x y h).1, fun x y h => (g.valid i x y h).2⟩⟩
  · exact (g.on_track i i.1 rfl 0 (Nat.zero_le F)).mpr ⟨rfl,rfl,fun _ => Nat.zero_le _⟩
  · intro t
    exact i.2.isLt.not_ge (((g.on_track i i.1 rfl F le_rfl).mp t).2.2 rfl)
  · rw [hp,g.level _ _ le_rfl,g.level _ _ (Nat.zero_le F)]
    push_cast; ring

theorem core [Fintype C] [Fintype D] (g : Grid C D a r w F B U) :
    ∃ P : Finset (C × C), (terminals P).card = Fintype.card C ∧
      P.card ≤ Fintype.card (Track D a r w) + Fintype.card C ∧
      ∀ H, Spans g.core H P 0 →
        Fintype.card (Grid.Index D a r w F) ≤ H.edgeFinset.card := by
  let A := univ.image fun p => (g.point p 0,g.point p F)
  let Z := univ.image fun x : C => (x,x)
  refine ⟨A ∪ Z, ?_, (card_union_le ..).trans (Nat.add_le_add
    (card_image_le.trans card_univ.le) (card_image_le.trans card_univ.le)),?_⟩
  · rw [show terminals (A ∪ Z) = univ by
      apply eq_univ_of_forall
      intro x
      exact mem_union_left _ (mem_image.mpr ⟨(x,x),mem_union_right _
        (mem_image.mpr ⟨x,mem_univ _,rfl⟩),rfl⟩),card_univ]
  intro H sp
  rw [← card_univ]
  apply card_le_card_of_injOn g.embed _ g.embed.injective.injOn
  intro i _
  obtain ⟨e⟩ := expose g i
  have mem : (g.point i.1 0,g.point i.1 F) ∈ A ∪ Z :=
    mem_union_left _ (mem_image_of_mem _ (mem_univ i.1))
  exact mem_edgeFinset.mpr (e.forced sp.1 (by simpa using sp.2 _ mem))

theorem tracks (t : ℕ) (ht : 0 < t) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (P : Finset (V × V)),
      Fintype.card V = 48*t^5 ∧ (terminals P).card = 48*t^5 ∧ P.card ≤ 49*t^5 ∧
      ∀ H, Spans G H P 0 → t^6 ≤ H.edgeFinset.card := by
  let g := (plane (q := t) (F := t) (J := 1) (r := t) (k := 1)
    ht ht (by decide) (by ring) (by ring)).make
  obtain ⟨P,hT,hP,hard⟩ := core g
  have n : Fintype.card (Chart.Box t t 1) = 48*t^5 := by rw [Chart.box]; ring
  refine ⟨_,inferInstance,g.core,P,n,hT.trans n,hP.trans_eq ?_,?_⟩
  · simp only [n,Track,Geometry.Group,Key,Fintype.card_prod,Fintype.card_fin]; ring
  intro H hs
  apply le_trans _ (hard H hs)
  simp only [Grid.Index,Track,Geometry.Group,Key,Fintype.card_prod,Fintype.card_fin]
  exact le_of_eq (by ring)
end
end Consequences
