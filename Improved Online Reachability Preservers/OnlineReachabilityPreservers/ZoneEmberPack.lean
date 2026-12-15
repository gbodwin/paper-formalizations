import OnlineReachabilityPreservers.ZoneEmberPrior
import OnlineReachabilityPreservers.ZoneEmberVertex
import OnlineReachabilityPreservers.ReturnStartsCaps

/-! Two reserves of earlier paths and one of vertices. Distinct arrivals on a shared path are separated by the earlier-path choices. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ember
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}
open HalfCrossing
variable {mid : Fin p → List (Fin n)}

structure Exit (rows mid core : Fin p → List (Fin n)) (i j c : Fin p) (y z : Fin n) : Prop where
  active : y ∈ core i
  meet : y ∈ mid j
  first : Arc.Clear mid j i y
  step : Before rows j y z
  land : z ∈ rows c
  last : Arc.Clear rows c j z
  early : c < j
  idle : core j = []
  quiet : core c = []
  absent : ∀ b, z ∉ core b

def Supply (rows mid core : Fin p → List (Fin n)) (D L : ℕ) :=
  ∀ i y, y ∈ core i → ∃ f : Fin D ↪ Fin p, ∀ d, ∃ g : Fin L ↪ Fin n, ∀ t,
    ∃ r : Fin D ↪ Fin p, ∀ e, Exit rows mid core i (f d) (r e) y (g t)

theorem pack {old : Fin p → List (Fin n)} {C B : Finset (Fin p)}
    (ss : ∀ i, (rows i).Nodup) (first : Beryl.Rich rows old C D)
    (cut : Hidden old mid L) (next : Beryl.Rich mid core B D) :
    Supply rows mid core D L := by
  classical
  intro i y a
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin D) (β := ↥(Beryl.pool mid B y i)) (by simpa using next.many i y a)
  refine ⟨f.trans (Function.Embedding.subtype _),fun d => ?_⟩
  obtain ⟨idle,m,_,safe⟩ := mem_filter.mp (f d).property
  obtain ⟨g,pay⟩ := cut.supplied _ _ m
  refine ⟨g,fun t => ?_⟩
  obtain ⟨step,absent⟩ := pay t
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin D) (β := ↥(Beryl.pool rows C (g t) (f d).val))
    (by simpa using first.many _ _ step.2.1)
  refine ⟨r.trans (Function.Embedding.subtype _),fun e => ?_⟩
  obtain ⟨quiet,land,early,last⟩ := mem_filter.mp (r e).property
  refine ⟨a,m,safe,listBefore_of_sublist (ss _) (first.sub _) step,land,last,early,?_,?_,
    fun b on => absent b ((next.sub _).subset on)⟩
  · exact List.eq_nil_iff_forall_not_mem.mpr fun v on => next.active _ v on idle
  exact List.eq_nil_iff_forall_not_mem.mpr fun v on =>
    first.active _ v ((cut.sub _).subset ((next.sub _).subset on)) quiet

end OnlineReachabilityPreservers.Detour.Ember
