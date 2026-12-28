import RestorableShortestPaths.CoreReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Exact distances and preserver composition

Distances are optional naturals. A disconnected pair has value `none`, while
a diagonal pair has `some 0`. For an (f+1)-restorable family, a graph that
contains the selected paths from s and t for at most f failures preserves
their distance under at most f+1 failures. This is the common argument of
Algorithm 1 and Theorems 30 and 31.
-/

namespace RestorableShortestPaths

universe u

variable {V : Type u} {G H J : Graph V} {s t x y : V}
  {p q F : Route V} {e : Arc V} {ρ : Family V} {f : Nat}

def Subgraph (H G : Graph V) : Prop := ∀ {x y}, H.adj x y → G.adj x y

theorem Subgraph.trans (h : Subgraph H G) (k : Subgraph J H) : Subgraph J G :=
  fun ha => h (k ha)

theorem Subgraph.without (h : Subgraph H G) (F : Route V) :
    Subgraph (H.without F) (G.without F) := by
  intro x y ha
  obtain ⟨hadj,hfree⟩ := (Graph.without_adj F).mp ha
  exact (Graph.without_adj F).mpr ⟨h hadj,hfree⟩

theorem Graph.without_sub (G : Graph V) (F : Route V) : Subgraph (G.without F) G :=
  fun ha => ((Graph.without_adj F).mp ha).1

@[ext] theorem Graph.ext (h : ∀ x y, G.adj x y ↔ H.adj x y) : G = H := by
  cases G
  cases H
  congr 1
  funext x y
  exact propext (h x y)

theorem Graph.delete_inactive (h : ¬ G.adj e.1 e.2) : G.delete e = G := by
  ext x y
  refine ⟨fun ha => ha.1,fun ha => ⟨ha,?_⟩⟩
  intro he
  rcases he with he | he
  · rw [← he] at h
    exact h ha
  · have he' : (y,x) = e := by simpa using congrArg Prod.swap he
    rw [← he'] at h
    exact h (G.symm ha)

theorem Valid.tail (h : Valid G (e :: F)) : Valid G F :=
  fun _ ha => h _ (List.mem_cons_of_mem _ ha)

theorem Walk.transfer (h : Walk G s t p) (ha : ∀ a ∈ p, H.adj a.1 a.2) : Walk H s t p := by
  induction h with
  | nil => exact .nil _
  | cons _ _ ih =>
    obtain ⟨h₁,h₂⟩ := List.forall_mem_cons.mp ha
    exact .cons h₁ (ih h₂)

theorem Walk.mono (h : Walk H s t p) (hs : Subgraph H G) : Walk G s t p :=
  h.transfer (fun _ ha => hs (h.mem_adj ha))

theorem Walk.restrict (h : Walk H s t p) (hw : Walk (G.without F) s t p) :
    Walk (H.without F) s t p := by
  apply h.transfer
  intro a ha
  exact (Graph.without_adj F).mpr ⟨h.mem_adj ha,((Graph.without_adj F).mp (hw.mem_adj ha)).2⟩

theorem Reach.mono (h : Reach H s t) (hs : Subgraph H G) : Reach G s t := by
  obtain ⟨_,hw⟩ := h
  exact (hw.mono hs).reach

noncomputable def distance (G : Graph V) (s t : V) : Option Nat := by
  classical
  exact if h : Reach G s t then some h.shortest.choose.length else none

theorem Shortest.distance (h : Shortest G s t p) :
    RestorableShortestPaths.distance G s t = some p.length := by
  unfold RestorableShortestPaths.distance
  rw [dite_eq_left h.walk.reach]
  have k := h.walk.reach.shortest.choose_spec
  exact congrArg some (Nat.le_antisymm (k.min _ h.walk) (h.min _ k.walk))

theorem distance_unreachable (h : ¬ Reach G s t) : distance G s t = none := by
  unfold distance
  rw [dite_eq_right h]

theorem distance_none_iff : distance G s t = none ↔ ¬ Reach G s t := by
  refine ⟨?_,distance_unreachable⟩
  intro he hr
  obtain ⟨_,hp⟩ := hr.shortest
  rw [hp.distance] at he
  contradiction

@[simp] theorem distance_self (G : Graph V) (s : V) : distance G s s = some 0 :=
  (Shortest.nil s).distance

theorem distance_of_witness (hsub : Subgraph H G)
    (hw : Reach G s t → ∃ p, Shortest G s t p ∧ Walk H s t p) :
    distance H s t = distance G s t := by
  by_cases hr : Reach G s t
  · obtain ⟨p,hp,hq⟩ := hw hr
    have hp' : Shortest H s t p := ⟨hq,fun _ ha => hp.min _ (ha.mono hsub)⟩
    rw [hp.distance,hp'.distance]
  · rw [distance_unreachable hr,distance_unreachable (fun h => hr (h.mono hsub))]

/-- Definition 4 with equality also when a pair becomes disconnected. -/
def Preserver (G H : Graph V) (S T : Finset V) (f : Nat) : Prop :=
  Subgraph H G ∧ ∀ F, Valid G F → F.length ≤ f →
    ∀ s ∈ S, ∀ t ∈ T, distance (H.without F) s t = distance (G.without F) s t

/-- The original graph H contains the selected outgoing paths for source s
for the stated budget. This property is imposed before deleting any edges. -/
def Stores (G H : Graph V) (ρ : Family V) (f : Nat) (s : V) : Prop :=
  ∀ F, Valid G F → F.length ≤ f → ∀ t, Reach (G.without F) s t → Walk H s t (ρ F s t)

theorem Stores.mono (h : Stores G H ρ f s) (hs : Subgraph H J) : Stores G J ρ f s :=
  fun _ hv hf _ hr => (h _ hv hf _ hr).mono hs

theorem Stores.witness (hs : Stores G H ρ f s) (hr : RPTS G (f+1) ρ)
    (hv : Valid G F) (hf : F.length ≤ f) (hj : Reach (G.without F) s t) :
    ∃ p, Shortest (G.without F) s t p ∧ Walk (H.without F) s t p := by
  have hp := (hr F hv (by omega)).hit hj
  exact ⟨_,hp,(hs _ hv hf _ hj).restrict hp.walk⟩

theorem Stores.extra_failure (hs : Stores G H ρ f s) (ht : Stores G H ρ f t)
    (hr : RPTS G (f+1) ρ) (ha : Restorable G (f+1) ρ)
    (hv : Valid G F) (hf : F.length ≤ f+1) (hj : Reach (G.without F) s t) :
    ∃ p, Shortest (G.without F) s t p ∧ Walk (H.without F) s t p := by
  cases F with
  | nil => exact hs.witness hr hv (Nat.zero_le _) hj
  | cons e F =>
    have hlen : F.length ≤ f := Nat.le_of_succ_le_succ hf
    by_cases he : (G.without F).adj e.1 e.2
    · obtain ⟨x,hx,hy,hp⟩ := ha F hv.tail (by omega) e he s t hj
      have hw := (hs F hv.tail hlen x hx).append (ht F hv.tail hlen x hy).reverse
      exact ⟨_,hp,hw.restrict hp.walk⟩
    · rw [Graph.without_cons,Graph.delete_inactive he] at hj
      have hp := (hr F hv.tail (by omega)).hit hj
      have hp' : Shortest (G.without (e::F)) s t (ρ F s t) := by
        rw [Graph.without_cons,Graph.delete_inactive he]
        exact hp
      exact ⟨_,hp',(hs _ hv.tail hlen _ hj).restrict hp'.walk⟩

theorem Stores.distance_eq (hs : Stores G H ρ f s) (ht : Stores G H ρ f t)
    (hsub : Subgraph H G) (hr : RPTS G (f+1) ρ) (ha : Restorable G (f+1) ρ)
    (hv : Valid G F) (hf : F.length ≤ f+1) :
    distance (H.without F) s t = distance (G.without F) s t :=
  distance_of_witness (hsub.without F) (hs.extra_failure ht hr ha hv hf)

end RestorableShortestPaths
