import OnlineReachabilityPreservers.GladeEndpoint
import OnlineReachabilityPreservers.GroveNear

/-! Count each reversible comparison once, regardless of its return witnesses. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Glade
open Finset Grove
variable {V I : Type*} [LinearOrder V] {rows : I → List V} {h : ℕ} {i : I} {e : V × V}

open scoped Classical in
noncomputable def pairs (rows : I → List V) (h : ℕ) (i : I) :=
  ((rows i).toFinset ×ˢ (rows i).toFinset).filter fun e => Back rows h i e.1 e.2

theorem mem_pairs : e ∈ pairs rows h i ↔ Back rows h i e.1 e.2 := by
  classical
  refine ⟨fun m => (mem_filter.mp m).2,fun m => mem_filter.mpr ⟨?_,m⟩⟩
  exact mem_product.mpr ⟨List.mem_toFinset.mpr m.1.1,List.mem_toFinset.mpr m.1.2.1⟩

theorem support_bound (rows : I → List V) (h : ℕ) (i : I) :
    (support (pairs rows h i)).card ≤ (rows i).length := by
  apply (card_le_card ?_).trans (List.toFinset_card_le _)
  intro x hit
  rcases mem_union.mp hit with first|last
  · obtain ⟨e,m,rfl⟩ := mem_image.mp first
    exact List.mem_toFinset.mpr (mem_pairs.mp m).1.1
  obtain ⟨e,m,rfl⟩ := mem_image.mp last
  exact List.mem_toFinset.mpr (mem_pairs.mp m).1.2.1

theorem forest_bound (forest : Forest rows h) (i : I) :
    (pairs rows h i).card ≤ (rows i).length := by
  classical
  obtain ⟨E,_,_,single,cover⟩ := forest
  let child (e : V × V) := if E i e.1 e.2 then e.2 else e.1
  apply (card_le_card_of_injOn child ?_ ?_).trans (List.toFinset_card_le _)
  · intro e m
    have on := (mem_pairs.mp m).1
    apply List.mem_toFinset.mpr
    unfold child
    split
    · exact on.2.1
    exact on.1
  rintro ⟨a,b⟩ m ⟨c,d⟩ n eq
  have ab := mem_pairs.mp m
  have cd := mem_pairs.mp n
  have l := cover i a b ab
  have r := cover i c d cd
  have first : (rows i).idxOf a < (rows i).idxOf b := ab.1.2.2
  have last : (rows i).idxOf c < (rows i).idxOf d := cd.1.2.2
  simp only [child] at eq
  by_cases p : E i a b <;> by_cases q : E i c d <;> simp [p,q] at eq
  · subst d
    exact Prod.ext (single i _ _ _ p q) rfl
  · subst c
    have bad := single i _ _ _ p (r.resolve_left q)
    subst d
    exact (lt_asymm first last).elim
  · subst d
    have bad := single i _ _ _ (l.resolve_left p) q
    subst c
    exact (lt_asymm first last).elim
  subst c
  exact Prod.ext rfl (single i _ _ _ (l.resolve_left p) (r.resolve_left q))

end OnlineReachabilityPreservers.Detour.Glade
