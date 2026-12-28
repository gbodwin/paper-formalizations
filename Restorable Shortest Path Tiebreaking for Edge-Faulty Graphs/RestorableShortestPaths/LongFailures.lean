import RestorableShortestPaths.OptimalPacking
import Mathlib.Tactic.Linarith

/-! # The long terminal detours in the two-fault sourcewise bound

For a fixed target, all sufficiently long optimal terminal segments in a
common surviving graph converge. One common set of predecessors serves
every fault list internal to the union of those replacement paths and the
baseline. The set uses separate, globally consistent weights only on its
final legs. The two-fault paths themselves do not need a fixed tie rule.
-/

namespace RestorableShortestPaths.InternalFaults.Long

open Preferred
variable {V W : Type*} [Lean.Grind.AddCommMonoid W] [LE W] [Std.IsPreorder W] [Lean.Grind.OrderedAdd W]
    {G J : Graph V} {ρ : Family V} {w : Arc V → W} {S : Finset V} {t : V} {L : Nat}

structure Segment (J : Graph V) (ρ : Family V) (w : Arc V → W) (S : Finset V) (t : V) (L : Nat) where
  s : V
  hs : s ∈ S
  e : Arc V
  he : e ∈ ρ [] s t
  a : V
  lead : Route V
  tail : Route V
  split : ρ [e] s t = lead++tail
  opt : Opt J w a t tail
  long : L*L ≤ tail.length

abbrev FamilyOf (J : Graph V) (ρ : Family V) (w : Arc V → W) (S : Finset V) (t : V) (L : Nat) :=
  Segment J ρ w S t L

def covered (J : Graph V) (ρ : Family V) (w : Arc V → W) (S : Finset V) (t : V) (L : Nat) (v : V) : Prop :=
  baseline (ρ []) S t v ∨ ∃ z : FamilyOf J ρ w S t L, v ∈ vertices t (ρ [z.e] z.s t)

variable [DecidableEq V] [Fintype V]

noncomputable def anchors (J : Graph V) (ρ : Family V) (w : Arc V → W) (S : Finset V) (t : V) (L : Nat) :=
  nearby (fun z : FamilyOf J ρ w S t L => backwards z.tail) L

omit [DecidableEq V] in
theorem anchors_bound (hL : 0<L) : (anchors J ρ w S t L).card*L ≤ Fintype.card V :=
  optimal_nearby _ _ (fun z => z.opt) L hL (fun z => z.long)

omit [Fintype V] in
theorem last_mem {s : V} {p : Route V} {π : Scheme V}
    (h : Tiebreaking G π) (x : V)
    (hx : x ∈ vertices t (π s t)) (hne : x ≠ t) (hw : Walk G x t p) (hl : p.length ≤ L) :
    x ∈ (backwards (π s t)).take L := by
  have hh := near_mem h (S := {s}) ⟨s,Finset.mem_singleton_self _,hx⟩ hne hw hl
  simpa [near,backwards,List.take_reverse,List.map_drop] using hh

omit [Std.IsPreorder W] [Lean.Grind.OrderedAdd W] in
theorem anchor_catches (hπ : Tiebreaking G (ρ []))
    (hr : ∀ a ∈ S, ∀ b ∈ ρ [] a t, Tiebreaking (G.without [b]) (ρ [b])) (hL : 0<L)
    {x : V} {p : Route V} (hx : covered J ρ w S t L x) (hb : ¬baseline (ρ []) S t x)
    (hw : Walk (trimmed G (baseline (ρ []) S t)) x t p) (hl : p.length ≤ L) :
    x ∈ anchors J ρ w S t L := by
  classical
  obtain ⟨z,hz⟩ := hx.resolve_left hb
  have sub' : Subgraph (trimmed G (baseline (ρ []) S t)) (G.without [z.e]) := sub (inside_one hπ z.hs z.he)
  have he : x ≠ t := by rintro rfl;exact hb ⟨z.s,z.hs,List.mem_append_right _ List.mem_cons_self⟩
  have hm := last_mem (hr _ z.hs _ z.he) x hz he (hw.mono sub') hl
  have hle : L ≤ (backwards z.tail).length := by
    simp only [backwards,List.length_reverse,List.length_map]
    exact (by simpa using Nat.mul_le_mul_left L hL : L ≤ L*L).trans z.long
  rw [z.split] at hm
  have br : backwards (z.lead++z.tail) = backwards z.tail++backwards z.lead := by simp [backwards]
  rw [br,List.take_append_of_le_length hle] at hm
  obtain ⟨j,hj,eq⟩ := List.mem_take_iff_getElem.mp hm
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,z,⟨j,(Nat.lt_min.mp hj).2⟩,(Nat.lt_min.mp hj).1,eq⟩

theorem cover (hπ : Tiebreaking G (ρ []))
    (hr : ∀ a ∈ S, ∀ b ∈ ρ [] a t, Tiebreaking (G.without [b]) (ρ [b])) (hL : 0<L) :
    ∃ A : Finset V, L*A.card ≤ 3*Fintype.card V+2*S.card*L^2 ∧ (∀ x ∈ A, G.adj x t) ∧
      ∀ s ∈ S, ∀ F, inside (covered J ρ w S t L) F → Serves G A s t F := by
  classical
  let B := covered J ρ w S t L
  obtain ⟨b,δ,_,_,h⟩ := theorem20 (trimmed G B) finiteVertices
  obtain ⟨τ,hτ⟩ := (h 0).generate
  have hg : Generated (trimmed G B) (perturbed b δ) (τ []) := hτ [] (by simp [Valid]) le_rfl
  let A := Finset.univ.filter (fun x => Exit G B (perturbed b δ) t x)
  have hh := enlarged_bound hπ hL (fun v hv => (show B v from Or.inl hv)) (anchors J ρ w S t L)
    (fun _ _ hx hb hw hl => anchor_catches hπ hr hL hx hb hw hl) A (fun _ hx => (Finset.mem_filter.mp hx).2)
  have hl := anchors_bound (J := J) (ρ := ρ) (w := w) (S := S) (t := t) hL
  refine ⟨A,by nlinarith only [hh,hl],?_,?_⟩
  · intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨_,ha⟩ | ⟨_,_,_,hq,he⟩
    · exact ha
    · exact (hq.shortest.walk.mem_adj he.mem).1
  · intro s hs F hi hj hne
    have hb : B s := Or.inl ⟨s,hs,(hπ.hit (hj.mono (G.without_sub F))).walk.start_mem⟩
    obtain ⟨p,hp⟩ := hj.shortest
    obtain ⟨q,x,hq,he,hx⟩ := exit_cover hg hb hi hp hne
    exact ⟨q,x,hq,he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩

end RestorableShortestPaths.InternalFaults.Long

