import LightEFTSpanners.CorrectedPackingReduction

/-! Execute contractions and splices, stopping after at most one
step per original edge identity. Cache all endpoints after each
reduction. No connectivity table, split or coloring is an input. -/
namespace LightEFTSpanners.Pack
open Finset
variable {n k : ℕ} {E : Type*} [DecidableEq E]

structure Memo (E A : Type*) where
  table : List (E × A)
  fallback : E → A

@[noinline] def freeze {A : Type*} (es : List E) (f : E → A) : Memo E A :=
  ⟨es.map (fun e => (e,f e)),f⟩

def read {A : Type*} (m : Memo E A) (i : E) :=
  match m.table.find? (fun t => t.1 == i) with
  | some t => t.2
  | none => m.fallback i

theorem read_freeze {A : Type*} (es : List E) (f : E → A) : read (freeze es f) = f := by
  funext i
  unfold read freeze
  dsimp only
  cases h : (es.map fun e => (e,f e)).find? (fun t => t.1 == i) with
  | none => rfl
  | some t =>
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    have hh := List.find?_some h
    have he : e = i := eq_of_beq hh
    simp [he]

abbrev EndTable (n : ℕ) (E : Type*) := Memo E (Fin n × Fin n)
abbrev ColorTable (E : Type*) (k : ℕ) := Memo (Fin k) (Finset E)

def descend (es : List E) (k : ℕ) :
    ℕ → EndTable n E → Finset E → ColorTable E k :=
  Nat.rec (fun _ _ => freeze (List.finRange k) (fun _ => ∅)) (fun _ recCall G D =>
    if D.Nonempty then
      let s := reduce (read G) D es k
      let A := recCall (freeze es s.net) s.edges
      freeze (List.finRange k) (s.lift (read A))
    else freeze (List.finRange k) (fun _ => ∅))

def allocate (G : Net (Fin n) E) (es : List E) (k : ℕ) : Colors E k :=
  read (descend es k es.length (freeze es G) es.toFinset)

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
    Connects G D (read (descend es k fuel (freeze es G) D)) := by
  induction fuel generalizing G D with
  | zero =>
    have he : D = ∅ := card_eq_zero.mp (by omega)
    subst D
    change Connects G ∅ (read (freeze (List.finRange k) (fun _ => ∅)))
    rw [read_freeze]
    exact empty_connects G k
  | succ fuel ih =>
    change Connects G D (read (if D.Nonempty then
      let s := reduce (read (freeze es G)) D es k
      freeze (List.finRange k) (s.lift (read (descend es k fuel (freeze es s.net) s.edges)))
      else freeze (List.finRange k) (fun _ => ∅)))
    rw [read_freeze]
    by_cases hd : D.Nonempty
    · rw [ite_eq_left hd]
      dsimp only
      rw [read_freeze]
      obtain ⟨hs,hl,he,hc⟩ := reduce_spec h hes hd hk
      exact hc _ (ih he (fun e hm => hes e (hs hm)) (by omega))
    · rw [ite_eq_right hd,read_freeze,not_nonempty_iff_eq_empty.mp hd]
      exact empty_connects G k

theorem allocate_spec (hk : 0 < k) (h : EvenNet G es.toFinset) :
    Connects G es.toFinset (allocate G es k) :=
  descent_spec hk h (fun _ he => List.mem_toFinset.mp he) _ (List.toFinset_card_le es)

end LightEFTSpanners.Pack
