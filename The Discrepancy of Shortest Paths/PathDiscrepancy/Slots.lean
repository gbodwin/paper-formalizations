import PathDiscrepancy.LineLayout

/-! Actual finite supports for the two drawings on page 38. -/
namespace PathDiscrepancy.Ladder
open Finset Diagram
variable {n : ℕ} {F : Finset (Finset ℕ)}

def verts (n : ℕ) : Finset V := range n ×ˢ univ
def slots (n : ℕ) : Finset Slot :=
  (range n ×ˢ {none}) ∪ (range (n-1) ×ˢ {some false,some true})
def keys (n : ℕ) := (slots n).image keyAt

theorem finite_counts (n : ℕ) :
    (verts n).card = 2*n ∧ (slots n).card = n + 2*(n-1) ∧
    (keys n).card = n + 2*(n-1) := by
  have sep : Disjoint ((range n) ×ˢ ({none} : Finset (Option Bool)))
      (range (n-1) ×ˢ {some false,some true}) := by
    rw [disjoint_left]
    rintro ⟨i,b⟩ h m
    simp at h m
    grind
  have card : (slots n).card = n + 2*(n-1) := by
    rw [slots,card_union_of_disjoint sep]
    simp [Nat.mul_comm]
  exact ⟨by simp [verts,Nat.mul_comm],card,
    (card_image_of_injective _ (show Function.Injective keyAt from fun u v => slot_inj u v)).trans card⟩

theorem rung_slot (i : ℕ) (hi : i < n) : (i,none) ∈ slots n :=
  mem_union.mpr (.inl (mem_product.mpr ⟨mem_range.mpr hi,mem_singleton_self _⟩))

theorem side_slot (i : ℕ) (hi : i+1 < n) (b : Bool) : (i,some b) ∈ slots n := by
  apply mem_union.mpr
  right
  exact mem_product.mpr ⟨mem_range.mpr (by omega),by cases b <;> simp⟩

theorem key_mem {u v : V} (hu : u.1 < n) (hv : v.1 < n) (h : grid u v) :
    s(u,v) ∈ keys n := by
  obtain ⟨i,b⟩ := u
  obtain ⟨j,d⟩ := v
  change i < n at hu
  change j < n at hv
  apply mem_image.mpr
  rcases h with ⟨e,ne⟩|⟨e,f|f⟩
  · change i = j at e
    subst j
    refine ⟨_,rung_slot i hu,?_⟩
    cases b <;> cases d <;> simp [keyAt] at ne ⊢
  · change b = d at e
    change i = j+1 at f
    subst i d
    exact ⟨_,side_slot j hu b,by simp [keyAt]⟩
  change b = d at e
  change j = i+1 at f
  subst j d
  exact ⟨_,side_slot i hv b,rfl⟩

theorem support {p : List V} (hp : p ∈ family n F) :
    p.toFinset ⊆ verts n ∧ (Edges.edges p).toFinset ⊆ keys n := by
  obtain ⟨_,chain,bound⟩ := valid hp
  refine ⟨fun u hu => mem_product.mpr
    ⟨mem_range.mpr (bound u (List.mem_toFinset.mp hu)),mem_univ _⟩,?_⟩
  intro e he
  obtain ⟨⟨x,y⟩,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  have pair : [x,y] <:+: p := (pair_mem _ _).mp m
  have xy : grid x y := (List.isChain_cons_cons.mp (List.IsChain.infix chain pair)).1
  exact key_mem (bound x (pair.subset (by simp))) (bound y (pair.subset (by simp))) xy

theorem forward_iff (u v : V) : grid u v ↔ forward u v ∨ forward v u := by
  obtain ⟨i,b⟩ := u
  obtain ⟨j,d⟩ := v
  cases b <;> cases d <;> simp [forward,grid,gx] <;> omega

theorem link_iff (u v : Slot) : line (keyAt u) (keyAt v) ↔ link u v ∨ link v u := by
  have rev : ∀ a b, line a b → line b a := by
    rintro a b ⟨ne,w,m,h⟩
    exact ⟨ne.symm,w,h,m⟩
  constructor
  · intro h
    rcases lt_trichotomy (sx u) (sx v) with lt|eq|lt
    · exact .inl ⟨h,lt⟩
    · obtain ⟨ne,w,m,p⟩ := h
      obtain ⟨i, _|b⟩ := u <;> obtain ⟨j, _|d⟩ := v <;>
        simp [sx,keyAt,Sym2.mem_iff] at eq m p ne <;> grind
    exact .inr ⟨rev _ _ h,lt⟩
  exact fun h => h.elim (fun a => a.1) (fun a => rev _ _ a.1)

end PathDiscrepancy.Ladder
