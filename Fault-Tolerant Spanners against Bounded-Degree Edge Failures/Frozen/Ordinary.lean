prelude
import Comparison

namespace Girth
open JointCover
variable {N k f : Nat} {G H : List (Edge N)} {x y : Fin N} {l : List (Fin N)}

theorem walk_inventory (w : Walk G x y l) :
    ∃ p : List (Edge N), Trail id x y p ∧ p.length = l.length ∧ p ⊆ G := by
  induction w with
  | stop => exact ⟨[],.stay _,rfl,by simp⟩
  | @step x z y l h _ ih =>
    obtain ⟨p,ht,he,hs⟩ := ih
    have one : ∃ a ∈ G, Trail id x z [a] := by
      rcases h with h|h
      · exact ⟨_,h,.step (x,z)⟩
      · exact ⟨_,h,.flip (.step (z,x))⟩
    obtain ⟨a,ha,h⟩ := one
    refine ⟨_,.join h ht,by simp [he],?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact ha
    · exact hs he

theorem empty_faults {F : List (Edge N)} (h : ∀ v, load id F v ≤ 0) : F = [] := by
  cases F with
  | nil => rfl
  | cons a F =>
    have hh := h a.1
    simp [load,incident] at hh

theorem omit_cycle_edge (hk : 0 < k) {e : Edge N} (c : Cycle G e l)
    (hs : l.length+1 ≤ 2*k) :
    FaultSpanner id G (avoid G [e]) 0 (2*k-1) := by
  refine ⟨fun _ h => (avoid_iff.mp h).1,?_⟩
  intro F _ hl x y t hp
  obtain rfl := empty_faults hl
  obtain ⟨p,hp⟩ := hp
  apply substitute_bound hp
  intro a ha
  have hm := (avoid_iff.mp (hp.2.2 a ha)).1
  by_cases h : a = e
  · subst a
    obtain ⟨r,ht,he,hsub⟩ := walk_inventory c.2.1
    exact ⟨r,ht,by omega,fun _ h => avoid_iff.mpr ⟨hsub h,by simp⟩⟩
  · exact single_edge (avoid_iff.mpr ⟨avoid_iff.mpr ⟨hm,by simpa⟩,by simp⟩) (by omega)

theorem high_forces (hk : 0 < k) (hs : Simple G) (hg : Above G (2*k)) :
    Forced G f (2*k-1) := by
  intro H hp e he
  have h := hp.2 [] (by simp) (by simp [load]) e.1 e.2 1
    (single_edge (avoid_iff.mpr ⟨he,by simp⟩) (Nat.le_refl _))
  obtain ⟨p,ht,hl,hsub⟩ := h
  apply Classical.byContradiction
  intro no
  have hmap : ∀ a ∈ p, a ∈ avoid G [e] := by
    intro a ha
    have hh := (avoid_iff.mp (hsub a ha)).1
    exact avoid_iff.mpr ⟨hp.1 a hh,fun hm => no (List.mem_singleton.mp hm ▸ hh)⟩
  obtain ⟨b,hb,hle⟩ := (read_walk id ht (G := avoid G [e]) hmap).1
  have hlarge := detour hs hg he hb
  omega

/-- The non-fault version is exactly equivalent to high girth. -/
theorem ordinary_iff (hk : 0 < k) (hs : Simple G) :
    Forced G 0 (2*k-1) ↔ Above G (2*k) := by
  refine ⟨?_,high_forces hk hs⟩
  intro h e l c
  apply Nat.lt_of_not_le
  intro hle
  have he := h _ (omit_cycle_edge hk c hle) c.1
  exact (avoid_iff.mp he).2 List.mem_cons_self
end Girth
