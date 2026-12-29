import Spanning.Stars
import Spanning.Oracle

/-! Printed pp. 24–26. Round indices start at zero, so stage t corresponds
to the start of round t+1. A retained cluster grows by one-edge attachments
to members it had *before* the round. -/
namespace Spanning
open Finset
variable {V : Type} [DecidableEq V] {R : Graph V} {C B : Finset V} {i : ℕ}

def induced (R : Graph V) (C : Finset V) : Graph V :=
  R.filter fun e => e.1 ∈ C ∧ e.2 ∈ C

theorem induced_sub (R : Graph V) (C : Finset V) : induced R C ⊆ R := filter_subset _ _

theorem induced_grow (R : Graph V) (s : B ⊆ C) : induced R B ⊆ induced R C := by
  intro e he
  obtain ⟨a,b,c⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨a,s b,s c⟩

inductive Grew (R : Graph V) : ℕ → Finset V → Prop
| seed (x : V) : Grew R 0 {x}
| extend {i : ℕ} {B C : Finset V} : Grew R i B → B ⊆ C →
    (∀ x ∈ C, x ∉ B → ∃ y ∈ B, Link R x y) → Grew R (i+1) C

theorem Grew.radius (g : Grew R i C) :
    ∃ c ∈ C, ∀ x ∈ C, Short (induced R C) x c i := by
  induction g with
  | seed v =>
    exact ⟨v,mem_singleton_self _,fun x hx => by
      rw [mem_singleton.mp hx]; exact Short.refl _ _ _⟩
  | @extend t S T _ sub adj ih =>
    obtain ⟨c,cs,h⟩ := ih
    refine ⟨c,sub cs,fun x xt => ?_⟩
    by_cases xs : x ∈ S
    · exact ((h x xs).mono (induced_grow R sub)).relax (Nat.le_succ _)
    obtain ⟨y,ys,e⟩ := adj x xt xs
    have l : Link (induced R T) x y := by
      rcases e with a|a
      · exact .inl (mem_filter.mpr ⟨a,xt,sub ys⟩)
      · exact .inr (mem_filter.mpr ⟨a,sub ys,xt⟩)
    rw [Nat.add_comm t]
    exact l.short.join ((h y ys).mono (induced_grow R sub))

theorem claim_6_1 (g : Grew R i C) {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    Short (induced R C) x y (2*i) := by
  obtain ⟨c,_,h⟩ := g.radius
  rw [show 2*i = i+i by omega]
  exact (h x hx).join (h y hy).symm

/-- An extensional history of the data consulted in the query algorithm.
All finalization times use a zero-based index. -/
structure History (G : Graph V) (k : ℕ) where
  saved : Graph V
  sub : saved ⊆ G
  stop : V → ℕ
  limit : ∀ v, stop v < k
  cluster : ℕ → V → Finset V
  valid : ∀ t v, t ≤ stop v → v ∈ cluster t v ∧ Grew saved t (cluster t v)
  known : V → Finset V → Bool
  recorded : ∀ v S, known v S = true → ∃ x ∈ S, Link saved v x

namespace History
variable {G : Graph V} {k : ℕ} (h : History G k)

def test (v w : V) : Bool :=
  let S := h.cluster (h.stop v) w
  !(decide (v ∈ S) || h.known v S)

/-- The input pair is stored smaller-first, so equality always chooses the
lower ID on simple Fin n graphs. -/
def reply (e : V × V) : Bool :=
  decide (e ∈ h.saved) ||
    if h.stop e.1 ≤ h.stop e.2 then h.test e.1 e.2 else h.test e.2 e.1

def graph := G.filter fun e => h.reply e

theorem saved_kept : h.saved ⊆ h.graph := by
  intro e he
  exact mem_filter.mpr ⟨h.sub he,by simp [reply,he]⟩

theorem denied {v w : V} (early : h.stop v ≤ h.stop w) (no : h.test v w = false) :
    Short h.saved v w (2*k-1) := by
  obtain ⟨wm,g⟩ := h.valid _ _ early
  have t := h.limit v
  simp only [test,Bool.not_eq_false',Bool.or_eq_true,decide_eq_true_eq] at no
  rcases no with same|adj
  · exact ((claim_6_1 g same wm).mono (induced_sub _ _)).relax (by omega)
  · obtain ⟨x,xs,e⟩ := h.recorded _ _ adj
    exact (e.short.join ((claim_6_1 g xs wm).mono (induced_sub _ _))).relax (by omega)

theorem lemma_6_1 : Spanner G h.graph (2*k-1) := by
  apply spanner_of_edges (filter_subset _ _)
  intro e he
  by_cases yes : h.reply e = true
  · have := h.limit e.1
    exact (Short.edge (x := e.1) (y := e.2) (G := h.graph)
      (mem_filter.mpr ⟨he,yes⟩)).relax (by omega)
  apply Short.mono _ h.saved_kept
  unfold reply at yes
  split at yes
  · rename_i le
    exact h.denied le (by simpa using (not_or.mp (by simpa using yes :
      ¬(e ∈ h.saved ∨ h.test e.1 e.2 = true))).2)
  · rename_i gt
    exact (h.denied (Nat.le_of_not_ge gt) (by simpa using (not_or.mp
      (by simpa using yes : ¬(e ∈ h.saved ∨ h.test e.2 e.1 = true))).2)).symm

end History

variable {n k : ℕ}
def History.promised {G : Graph (Vertex n)} (h : History G k) : Decoder n :=
  fun x y => h.reply (key x y)

theorem History.symmetric {G : Graph (Vertex n)} (h : History G k) (x y : Vertex n) :
    h.promised x y = h.promised y x := by
  simp only [promised,key_swap x y]

theorem History.ordinary (input : Input n) (h : History input.graph k) (x y : Vertex n) :
    (input.adj x y && h.promised x y) = true ↔ key x y ∈ h.graph := by
  simp [Input.adj,promised,graph]

end Spanning
