import OnlineReachabilityPreservers.ZinniaLoad
import OnlineReachabilityPreservers.DiamondPred

/-! Every position from the start up to the middle can pair with every eligible destination. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Zinnia
open Finset HalfCrossing Yew
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

noncomputable def starts (t : Corner rows) : Finset (Fin n) := univ.filter (Step t)
noncomputable def exits (t : Corner rows) : Finset (Fin n) :=
  univ.filter fun v => ∃ b, Mixed t b v

def span (t : Corner rows) := (rows t.i).idxOf t.y - (rows t.i).idxOf t.x

theorem width (t : Corner rows) (ss : (rows t.i).Nodup) :
    span t ≤ (starts t).card := by
  have lt := t.xy.2.2
  have fit : (rows t.i).idxOf t.x + span t ≤ (rows t.i).length := by
    unfold span
    have := List.idxOf_lt_length_iff.mpr t.xy.2.1
    omega
  obtain ⟨f,h⟩ := Detour.interval_embedding _ ss fit
  have inside : Set.MapsTo f ↑(univ : Finset (Fin (span t))) ↑(starts t) := by
    intro l _
    obtain ⟨mem,e⟩ := h l
    have before : Before rows t.i (f l) t.y := by
      have bound : l.val < span t := l.isLt
      unfold span at bound
      exact ⟨mem,t.xy.2.1,by omega⟩
    refine mem_filter.mpr ⟨mem_univ _,?_,before⟩
    by_cases eq : t.x = f l
    · exact Or.inl eq
    have ne := mt (List.idxOf_inj t.xy.1).mp eq
    exact Or.inr ⟨t.xy.1,mem,by omega⟩
  simpa using card_le_card_of_injOn f inside f.injective.injOn

theorem rectangle (t : Corner rows) (ss : (rows t.i).Nodup)
    (one : Unique rows) (free : HalfBridgeFree (Before rows) 6)
    (w : Weight n) (rich : ∀ e ∈ starts t ×ˢ exits t,
      0 < w e) :
    span t * (exits t).card ≤ load rows w (t.i,t.y) := by
  let R := starts t ×ˢ exits t
  have witness {e : Ends n} (he : e ∈ R) : Step t e.1 ∧ ∃ b, Mixed t b e.2 :=
    ⟨(mem_filter.mp (mem_product.mp he).1).2,(mem_filter.mp (mem_product.mp he).2).2⟩
  have sub : R ⊆ gaps rows := by
    intro e m
    obtain ⟨s,b,g⟩ := witness m
    exact mem_filter.mpr ⟨mem_univ _,missing (q := (t.i,t.y)) ⟨t,b,s,g,rfl⟩ one free⟩
  have size : (∑ _e ∈ R, (1:ℕ)) = (starts t).card * (exits t).card := by simp [R]
  unfold load
  refine (Nat.mul_le_mul_right _ (width t ss)).trans (size.symm.trans_le ?_)
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  refine sum_le_sum fun e m => ?_
  obtain ⟨s,b,g⟩ := witness m
  have v : (t.i,t.y) ∈ visits rows e := mem_filter.mpr ⟨mem_univ _,t,b,s,g,rfl⟩
  simp only [v,↓reduceIte]
  exact rich e m

end OnlineReachabilityPreservers.Zinnia
