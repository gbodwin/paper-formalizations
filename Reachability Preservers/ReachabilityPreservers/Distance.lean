import ReachabilityPreservers.Graft
namespace ReachabilityPreservers.MDGC
open Finset Density Search
variable {V : Type*} [LinearOrder V] {G : Graph V} {s u v : V} {i q : ℕ}

theorem prepend (e : (s,u) ∈ G) (m : v ∈ layer G u i) : v ∈ layer G s (i+1) := by
  induction i generalizing v with
  | zero =>
    rw [mem_singleton.mp m]
    exact Rounding.advance (layer_start _ _ _) (.inr e)
  | succ i ih =>
    rcases mem_union.mp m with l|l
    · exact layer_mono _ _ _ (ih l)
    obtain ⟨⟨w,t⟩,a,rfl⟩ := mem_image.mp l
    exact Rounding.advance (ih (mem_filter.mp a).2) (.inr (mem_filter.mp a).1)

theorem flip_layer (m : v ∈ layer (rev G) s i) : s ∈ layer G v i := by
  induction i generalizing v with
  | zero => rw [mem_singleton.mp m]; exact layer_start _ _ _
  | succ i ih =>
    rcases mem_union.mp m with l|l
    · exact layer_mono _ _ _ (ih l)
    obtain ⟨⟨w,t⟩,a,rfl⟩ := mem_image.mp l
    exact prepend (mem_rev.mp (mem_filter.mp a).1) (ih (mem_filter.mp a).2)

def First (G : Graph V) (s v : V) (q : ℕ) :=
  v ∈ layer G s q ∧ ∀ i, v ∈ layer G s i → q ≤ i

open scoped Classical in
noncomputable def rank (G : Graph V) (s v : V) :=
  if e : ∃ q, v ∈ layer G s q then Nat.find e else 0

theorem earliest (r : Reach G s v) : First G s v (rank G s v) := by
  have e : ∃ q, v ∈ layer G s q := by
    induction r with
    | refl => exact ⟨0,layer_start _ _ _⟩
    | tail _ m ih =>
      obtain ⟨q,x⟩ := ih
      exact ⟨_,Rounding.advance x (.inr m)⟩
  classical
  simp only [rank,e,↓reduceDIte]
  exact ⟨Nat.find_spec e,fun _ m => Nat.find_min' e m⟩

theorem ancestor (a : First G s v q) (l : i ≤ q) :
    ∃ u, First G s u i ∧ v ∈ layer G u (q-i) := by
  induction q generalizing v with
  | zero =>
    have e : i = 0 := by omega
    exact ⟨v,e.symm ▸ a,layer_start _ _ _⟩
  | succ q ih =>
    by_cases f : i = q+1
    · exact ⟨v,f.symm ▸ a,layer_start _ _ _⟩
    rcases mem_union.mp a.1 with m|m
    · have := a.2 _ m
      omega
    obtain ⟨⟨w,t⟩,b,rfl⟩ := mem_image.mp m
    obtain ⟨e,z⟩ := mem_filter.mp b
    have y : First G s w q := ⟨z,fun j p =>
      Nat.le_of_succ_le_succ (a.2 _ (Rounding.advance p (.inr e)))⟩
    obtain ⟨u,k,h⟩ := ih y (by omega)
    refine ⟨u,k,?_⟩
    rw [show q+1-i = q-i+1 by omega]
    exact Rounding.advance h (.inr e)

variable [Fintype V]

theorem reach_size (G : Graph V) (r : V) : (fromNode G r).card ≤ G.card+1 := by
  have sub : fromNode G r ⊆ insert r (G.image Prod.snd) := by
    intro v m
    cases (from_spec _ _ _).mp m with
    | refl => exact mem_insert_self _ _
    | @tail u _ _ e => exact mem_insert_of_mem (mem_image.mpr ⟨(u,v),e,rfl⟩)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))

theorem close (r : Reach G s v) : v ∈ layer G s (min (Fintype.card V) (G.card+1)) := by
  have bound : rank G s v ≤ (fromNode G s).card := by
    have sub : range (rank G s v) ⊆ (fromNode G s).image (rank G s) := by
      intro i m
      obtain ⟨u,a,_⟩ := ancestor (earliest r) (mem_range.mp m).le
      have y := sound a.1
      have b := earliest y
      exact mem_image.mpr ⟨u,(from_spec _ _ _).mpr y,le_antisymm (b.2 _ a.1) (a.2 _ b.1)⟩
    simpa using (card_le_card sub).trans card_image_le
  exact Rounding.later (bound.trans (le_min (card_le_univ _) (reach_size _ _))) (earliest r).1
end ReachabilityPreservers.MDGC
