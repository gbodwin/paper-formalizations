import RestorableShortestPaths.PreserverGadget

namespace RestorableShortestPaths.PreserverLower.Attachment
variable {T : Type*} {σ χ : ℕ}
abbrev Point (T : Type*) (σ χ : ℕ) := Sum (Fin σ × T) (Fin χ)

def inside (i : Fin σ) (u : T) : Point T σ χ := .inl (i,u)
def outside (x : Fin χ) : Point T σ χ := .inr x

def adjacency (J : Graph T) (L : T → Prop) : Point T σ χ → Point T σ χ → Prop
  | .inl (i,u),.inl (j,v) => i=j ∧ J.adj u v
  | .inl (_,u),.inr _ | .inr _,.inl (_,u) => L u
  | .inr _,.inr _ => False

def graph (J : Graph T) (L : T → Prop) (σ χ : ℕ) : Graph (Point T σ χ) where
  adj := adjacency J L
  symm := by
    rintro (⟨i,u⟩|x) (⟨j,v⟩|y) h
    · exact ⟨h.1.symm,J.symm h.2⟩
    all_goals exact h
  loopless := by
    rintro (⟨i,u⟩|x) h
    · exact J.loopless h.2
    · exact h

variable {J : Graph T} {L : T → Prop}

def arcIn (i : Fin σ) (e : Arc (T)) : Arc (Point T σ χ) :=
  (inside i e.1,inside i e.2)

theorem inner_delete (i : Fin σ) (F : Route (T)) (u v : T) :
    ((graph J L σ χ).without (F.map (arcIn i))).adj (inside i u) (inside i v) ↔
      (J.without F).adj u v := by
  rw [Graph.without_adj,Graph.without_adj]
  have same (a : Arc (T)) : SameEdge (arcIn (χ := χ) i a) (inside i u,inside i v) ↔ SameEdge a (u,v) := by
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

theorem bridge_adj (i : Fin σ) (F : Route (T)) (u : T) (x : Fin χ) :
    ((graph J L σ χ).without (F.map (arcIn i))).adj (inside i u) (outside x) ↔
      L u := by
  rw [Graph.without_adj]
  simp [graph,adjacency,arcIn,inside,outside,SameEdge,Prod.swap]

theorem lift_valid (i : Fin σ) (F : Route (T)) (hf : Valid J F) :
    Valid (graph J L σ χ) (F.map (arcIn i)) := by
  rintro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  exact ⟨rfl,hf _ he⟩

theorem lift (i : Fin σ) (F : Route (T)) {u v : T} {r : Route (T)}
    (h : Walk (J.without F) u v r) :
    Walk ((graph J L σ χ).without (F.map (arcIn i))) (inside i u) (inside i v) (r.map (arcIn i)) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons ((inner_delete (L:=L) ..).mpr h) ih

/-- Decompose at the first outside vertex encountered. In particular, a
detour through another copy cannot improve the first arrival time. -/
theorem first {i : Fin σ} {x : Fin χ} {F : Route T} {u : T} (r : Route (Point T σ χ))
    (h : Walk ((graph J L σ χ).without (F.map (arcIn i))) (inside i u) (outside x) r) :
    ∃ v q y rest, L v ∧ Walk (J.without F) u v q ∧
      r=q.map (arcIn i)++(inside i v,outside y)::rest ∧
      Walk ((graph J L σ χ).without (F.map (arcIn i))) (outside y) (outside x) rest := by
  induction r generalizing u with
  | nil => cases h.nil_eq
  | cons a r ih =>
    obtain ⟨z,w⟩ := a
    obtain ⟨rfl,ha,tail⟩ := h.uncons
    have base := ((graph J L σ χ).without_sub _) ha
    rcases w with ⟨j,v⟩|y
    · obtain ⟨rfl,hv⟩ := base
      obtain ⟨w,q,y,rest,hh,hw,rfl,last⟩ := ih tail
      exact ⟨w,(u,v)::q,y,rest,hh,.cons ((inner_delete ..).mp ha) hw,rfl,last⟩
    · exact ⟨u,[],y,r,base,.nil _,rfl,tail⟩

end RestorableShortestPaths.PreserverLower.Attachment
