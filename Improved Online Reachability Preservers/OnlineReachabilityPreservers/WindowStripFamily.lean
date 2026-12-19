import OnlineReachabilityPreservers.WindowStripArrival

/-! Return to the paper's ordered-list definition with terminals in place. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip.Pattern
open Layout
open scoped Classical
variable {N t d : ℕ} [NeZero d] [Nontrivial (ZMod d)] (p : Pattern N t)
local notation "Before" => SourceAudit.BeforeIn

def family : p.Index d → List (Vertex N t d)
  | .inl i => (rows i).map Sum.inl
  | .inr e => [.inl (p.start e),.inr (p.finish e)]

theorem nodup (i : p.Index d) : (p.family i).Nodup := by
  cases i with
  | inl i => exact (simple i).map Sum.inl_injective
  | inr e => simp [family]

theorem on_old (i : Row N d) (x : Vtx N d) :
    Sum.inl x ∈ p.family (.inl i) ↔ x ∈ rows i := by simp [family]

local instance (priority := high) instVertexBEq : BEq (Vertex N t d) := instBEqOfDecidableEq
theorem place_old {i : Row N d} {x : Vtx N d} (hx : x ∈ rows i) :
    @List.idxOf _ instBEqOfDecidableEq (.inl x) (p.family (.inl i)) = (rows i).idxOf x := by
  have inside := List.idxOf_lt_length_of_mem hx
  have le : (rows i).idxOf x < (p.family (.inl i)).length := by simpa [family] using inside
  have h := (p.nodup (.inl i)).idxOf_getElem (i := (rows i).idxOf x) le
  simp only [family,List.getElem_map,List.getElem_idxOf inside] at h
  exact h

theorem forward {i : Row N d} {x y : Vtx N d} (h : Before rows i x y) :
    Before p.family (.inl i) (.inl x) (.inl y) := by
  refine ⟨(p.on_old _ _).mpr h.1,(p.on_old _ _).mpr h.2.1,?_⟩
  rw [p.place_old h.1,p.place_old h.2.1]
  exact h.2.2

theorem to_end (e : p.Port d) : Before p.family (.inr e)
    (.inl (p.start e)) (.inr (p.finish e)) := by
  simp [SourceAudit.BeforeIn,family]

theorem link (i : p.Index d) (x y : Vertex N t d) (h : Before p.family i x y) :
    p.Link i x y := by
  have ne := listBefore_ne h
  obtain ⟨a,b,c⟩ := h
  cases i with
  | inl i =>
    rw [family,List.mem_map] at a b
    obtain ⟨x,hx,rfl⟩ := a
    obtain ⟨y,hy,rfl⟩ := b
    rw [p.place_old hx,p.place_old hy] at c
    exact .old (as_step _ _ _ ⟨hx,hy,c⟩)
  | inr e =>
    simp only [family,List.mem_cons,List.not_mem_nil,or_false] at a b
    rcases a with rfl|rfl <;> rcases b with rfl|rfl
    · contradiction
    · exact .last e
    · simp [family] at c
    contradiction

theorem free (d : ℕ) [NeZero d] [Nontrivial (ZMod d)] :
    HalfBridgeFree (Before (@family N t d _ _ p)) 6 := by
  intro k h b
  exact p.allowed d h (b.mapPaths id Function.injective_id p.link)

variable {p} {x y : Vertex N t d} {i j : p.Index d}

theorem no_back (h : Before p.family i x y) (e : Before p.family j y x) : False := by
  have a := p.link _ _ _ h
  have b := p.link _ _ _ e
  exact Layout.no_back (a.back b.left).2 (b.back a.left).2

theorem linear (ne : i ≠ j) (xi : x ∈ p.family i) (xj : x ∈ p.family j)
    (yi : y ∈ p.family i) (yj : y ∈ p.family j) : x = y := by
  by_contra diff
  rcases listBefore_total xi yi diff with a|a <;>
    rcases listBefore_total xj yj diff with b|b
  · exact no_parallel_list_steps (p.free d) (by decide) ne a b
  · exact no_back a b
  · exact no_back a b
  exact no_parallel_list_steps (p.free d) (by decide) ne a b

end OnlineReachabilityPreservers.WindowStrip.Pattern
