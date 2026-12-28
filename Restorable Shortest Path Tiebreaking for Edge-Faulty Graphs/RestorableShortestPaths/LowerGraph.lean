import RestorableShortestPaths.AppendixRank
import RestorableShortestPaths.SymmetricWeights

/-! Appendix B's lower bound graph. Take σ disjoint finite combs and χ
additional vertices. Every additional vertex is adjacent to all terminals
of every comb. No terminal-spine shortcut is needed. -/
namespace RestorableShortestPaths.AppendixTree.Lower
open Comb
variable {ds : List ℕ} {σ χ : ℕ}

abbrev Point (ds : List ℕ) (σ χ : ℕ) := Sum (Fin σ × Vertex ds) (Fin χ)

def inside (i : Fin σ) (u : Vertex ds) : Point ds σ χ := .inl (i,u)
def outside (x : Fin χ) : Point ds σ χ := .inr x

def adjacency : Point ds σ χ → Point ds σ χ → Prop
  | .inl (i,u),.inl (j,v) => i=j ∧ (finite ds).adj u v
  | .inl (_,u),.inr _ | .inr _,.inl (_,u) => u.val.reverse ∈ terminals ds
  | .inr _,.inr _ => False

def graph (ds : List ℕ) (σ χ : ℕ) : Graph (Point ds σ χ) where
  adj := adjacency
  symm := by
    rintro (⟨i,u⟩|x) (⟨j,v⟩|y) h
    · exact ⟨h.1.symm,(finite ds).symm h.2⟩
    all_goals exact h
  loopless := by
    rintro (⟨i,u⟩|x) h
    · exact (finite ds).loopless h.2
    · exact h

def arcIn (i : Fin σ) (e : Arc (Vertex ds)) : Arc (Point ds σ χ) :=
  (inside i e.1,inside i e.2)

theorem inner_delete (i : Fin σ) (F : Route (Vertex ds)) (u v : Vertex ds) :
    ((graph ds σ χ).without (F.map (arcIn i))).adj (inside i u) (inside i v) ↔
      ((finite ds).without F).adj u v := by
  rw [Graph.without_adj,Graph.without_adj]
  have same (a : Arc (Vertex ds)) : SameEdge (arcIn (χ := χ) i a) (inside i u,inside i v) ↔ SameEdge a (u,v) := by
    obtain ⟨a,b⟩ := a
    simp [SameEdge,arcIn,inside,Prod.swap]
  constructor
  · rintro ⟨hadj,hf⟩
    exact ⟨hadj.2,fun a ha h => hf _ (List.mem_map_of_mem ha) ((same a).mpr h)⟩
  · rintro ⟨hadj,hf⟩
    refine ⟨⟨rfl,hadj⟩,?_⟩
    rintro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact fun h => hf _ ha ((same a).mp h)

theorem bridge_adj (i : Fin σ) (F : Route (Vertex ds)) (u : Vertex ds) (x : Fin χ) :
    ((graph ds σ χ).without (F.map (arcIn i))).adj (inside i u) (outside x) ↔
      u.val.reverse ∈ terminals ds := by
  rw [Graph.without_adj]
  simp [graph,adjacency,arcIn,inside,outside,SameEdge,Prod.swap]

theorem lift_valid (i : Fin σ) (F : Route (Vertex ds)) (hf : Valid (finite ds) F) :
    Valid (graph ds σ χ) (F.map (arcIn i)) := by
  rintro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  exact ⟨rfl,hf _ he⟩

theorem lift (i : Fin σ) (F : Route (Vertex ds)) {u v : Vertex ds} {r : Route (Vertex ds)}
    (h : Walk ((finite ds).without F) u v r) :
    Walk ((graph ds σ χ).without (F.map (arcIn i))) (inside i u) (inside i v) (r.map (arcIn i)) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons ((inner_delete ..).mpr h) ih

def level : Point ds σ χ → ℕ
  | .inl (_,v) => v.val.length
  | .inr _ => ds.sum+1

theorem terminal_level {u : Vertex ds} (hu : u.val.reverse ∈ terminals ds) :
    u.val.length=ds.sum := by
  obtain ⟨q,hq⟩ := terminal_iff.mp hu
  simpa [hq] using leaf_depth q

theorem step_level {a b : Point ds σ χ} (h : (graph ds σ χ).adj a b) :
    level b ≤ level a + 1 := by
  rcases a with ⟨i,u⟩|x <;> rcases b with ⟨j,v⟩|y
  · obtain ⟨_,h⟩ := h
    rcases h with ⟨bit,h⟩|⟨bit,h⟩ <;> simp [level,h]
    omega
  · change ds.sum+1 ≤ u.val.length+1
    rw [terminal_level h]
  · change v.val.length ≤ ds.sum+1+1
    rw [terminal_level h]; omega
  · exact h.elim

theorem walk_level {a b : Point ds σ χ} {r : Route (Point ds σ χ)}
    (h : Walk (graph ds σ χ) a b r) : level b ≤ level a+r.length := by
  induction h with
  | nil => simp
  | cons ha _ ih => have hh := step_level ha; simp only [List.length_cons]; omega

/-- A path reaching an outside vertex with exactly the level increase
consists of a walk inside the same copy and a single final bridge.
All failures supplied here belong to that copy. -/
theorem tight {i : Fin σ} {x : Fin χ} {F : Route (Vertex ds)} {u : Vertex ds}
    (r : Route (Point ds σ χ))
    (h : Walk ((graph ds σ χ).without (F.map (arcIn i))) (inside i u) (outside x) r)
    (len : ds.sum+1 = u.val.length+r.length) :
    ∃ v : Vertex ds, ∃ q : Route (Vertex ds), v.val.reverse ∈ terminals ds ∧
      Walk ((finite ds).without F) u v q ∧ r=q.map (arcIn i)++[(inside i v,outside x)] := by
  induction r generalizing u with
  | nil => cases h.nil_eq
  | cons a r ih =>
    obtain ⟨z,w⟩ := a
    obtain ⟨rfl,hadj,tail⟩ := h.uncons
    have base := ((graph ds σ χ).without_sub (F.map (arcIn i))) hadj
    rcases w with ⟨j,v⟩|y
    · obtain ⟨rfl,hv⟩ := base
      have hh := walk_level (tail.mono ((graph ds σ χ).without_sub _))
      have step := step_level (show (graph ds σ χ).adj (inside i u) (inside i v) from ⟨rfl,hv⟩)
      change ds.sum+1 ≤ v.val.length+r.length at hh
      change v.val.length ≤ u.val.length+1 at step
      simp only [List.length_cons] at len
      obtain ⟨v',q,hv',hw,rfl⟩ := ih tail (by omega)
      exact ⟨v',(u,v)::q,hv',.cons ((inner_delete ..).mp hadj) hw,rfl⟩
    · have ht := terminal_level (show u.val.reverse ∈ terminals ds from base)
      cases r with
      | nil =>
        obtain rfl : y=x := Sum.inr.inj tail.nil_eq
        exact ⟨u,[],base,.nil _,rfl⟩
      | cons a r => simp only [List.length_cons] at len; omega

end RestorableShortestPaths.AppendixTree.Lower
