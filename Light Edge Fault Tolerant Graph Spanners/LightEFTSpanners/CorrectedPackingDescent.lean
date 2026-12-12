import LightEFTSpanners.CorrectedPackingReduction

/-! Execute contractions and splices, stopping after at most one
step per original edge identity. Cache all endpoints after each
reduction. No connectivity table, split or coloring is an input. -/
namespace LightEFTSpanners.Pack
open Finset
variable {n k : ℕ} {E : Type*} [DecidableEq E]

def cache {A : Type*} (es : List E) (f : E → A) : E → A :=
  let table := es.map fun e => (e,f e)
  fun i => match table.find? (fun t => t.1 == i) with
    | some t => t.2
    | none => f i

theorem cache_eq {A : Type*} (es : List E) (f : E → A) : cache es f = f := by
  funext i
  unfold cache
  cases h : (es.map fun e => (e,f e)).find? (fun t => t.1 == i) with
  | none => rfl
  | some t =>
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    have hh := List.find?_some h
    have he : e = i := eq_of_beq hh
    simp [he]

def descend (es : List E) (k : ℕ) :
    ℕ → Net (Fin n) E → Finset E → Colors E k :=
  Nat.rec (fun _ _ _ => ∅) (fun _ recCall G D =>
    if D.Nonempty then
      let s := reduce G D es k
      let A := recCall (cache es s.net) s.edges
      cache (List.finRange k) (s.lift A)
    else fun _ => ∅)

def allocate (G : Net (Fin n) E) (es : List E) (k : ℕ) : Colors E k :=
  descend es k es.length G es.toFinset

variable {G : Net (Fin n) E} {D : Finset E} {es : List E}

omit [DecidableEq E] in
theorem empty_connects (G : Net (Fin n) E) (k : ℕ) :
    Connects G ∅ (fun _ : Fin k => ∅) := by
  refine ⟨fun _ => Subset.rfl,fun _ _ _ => disjoint_empty_left _,?_⟩
  intro a b h i S hs
  have hh := h S hs
  have hi := i.isLt
  omega

theorem descent_spec (hk : 0 < k) (h : EvenNet G D) (hes : ∀ e ∈ D, e ∈ es)
    (fuel : ℕ) (hf : D.card ≤ fuel) :
    Connects G D (descend es k fuel G D) := by
  induction fuel generalizing G D with
  | zero =>
    have he : D = ∅ := card_eq_zero.mp (by omega)
    subst D
    exact empty_connects G k
  | succ fuel ih =>
    change Connects G D (if D.Nonempty then
      let s := reduce G D es k
      cache (List.finRange k) (s.lift (descend es k fuel (cache es s.net) s.edges))
      else fun _ => ∅)
    by_cases hd : D.Nonempty
    · rw [ite_eq_left hd]
      dsimp only
      rw [cache_eq,cache_eq]
      obtain ⟨hs,hl,he,hc⟩ := reduce_spec h hes hd hk
      exact hc _ (ih he (fun e hm => hes e (hs hm)) (by omega))
    · rw [ite_eq_right hd,not_nonempty_iff_eq_empty.mp hd]
      exact empty_connects G k

theorem allocate_spec (hk : 0 < k) (h : EvenNet G es.toFinset) :
    Connects G es.toFinset (allocate G es k) :=
  descent_spec hk h (fun _ he => List.mem_toFinset.mp he) _ (List.toFinset_card_le es)

end LightEFTSpanners.Pack
