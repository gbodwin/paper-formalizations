import VFTEmulators.QuotaScale
namespace VFTEmulators.Aggregate
open Finset Live VFTEmulators.Inter Chrono
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [DecidableEq B]
  {k d f b L j τ : ℕ} {S : Graph V} (D : View B S k)
  {G : Graph V} {W : Sym2 V → ℝ≥0∞} {H : Sym2 B → Graph V}
  {P : Sym2 B → Fin k → Finset (Finset V)}
local notation "N" => Fintype.card V

variable [Fintype V] [Fintype B] {x y : B} {p : Word B} {e : Sym2 B}
def screened (P : Sym2 B → Fin k → Finset (Finset V)) (p : Word B) :=
  p ≠ [] → ∃ u, u%2 = 0 ∧ Seg D (Record.clearOf D.π P) u p
omit [Fintype V] [Fintype B] in
theorem descend {l r : Word B} (a : screened D P (l ++ e :: r)) (top : Top D (l ++ e::r) e) :
    screened D P l ∧ screened D P r := by
  obtain ⟨u,z,h⟩ := a (by simp)
  obtain ⟨hl,hr⟩ := cut D h
  refine ⟨fun non => ⟨_,?_,hl⟩,fun _ => ⟨_,z,hr⟩⟩
  have n := List.length_pos_of_ne_nil non
  have g := peak D h top (by simp;omega)
  omega

omit [Fintype B] in
theorem saturated {uv : V × V} (a : p ∈ Chrono.fresh D τ j e uv)
    (no : p ∉ chosen D τ (j+1) uv) : uv ∈ fullPairs D τ j := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra! g
  have len : (byTime (Chrono.pool D τ j uv) (time D)).length ≤ τ^((j+1)/2) := by
    simpa [byTime] using g.le
  apply no
  rw [chosen_eq,first,List.take_of_length_le len]
  exact List.mem_toFinset.mpr (List.mem_mergeSort.mpr (mem_toList.mpr (mem_filter.mp a).1))

theorem prevent {uv : V × V} (i : Fin k) (a : p ∈ Chrono.fresh D τ i.val e uv)
    (guard : screened D P p) (clear : Record.clearOf D.π (combined D P τ) p)
    (top : Top D p e) : p ∈ chosen D τ (i.val+1) uv := by
  by_contra no
  have z : i.val ≠ 0 := by
    intro g
    have m : p ∈ Chrono.rejected D τ i.val e uv := mem_sdiff.mpr ⟨a,no⟩
    rw [g,Chrono.singleton] at m;exact notMem_empty _ m
  obtain ⟨u,even,seg⟩ := guard (by intro eq;have := top.1;rw [eq] at this;contradiction)
  have size := (info D seg).1
  obtain ⟨len,ep,inc⟩ := poolInfo D τ (mem_filter.mp a).1
  have m : p ∈ pieces D P τ i.val := by
    refine mem_biUnion.mpr ⟨uv,saturated D a no,mem_biUnion.mpr ⟨⟨u,by omega⟩,mem_univ _,?_⟩⟩
    rw [ite_eq_left even]
    exact (group_iff D).mpr ⟨len,seg,ep,empty_subset _⟩
  apply clear p (List.infix_refl _) e top.1 i
  apply mem_union_right
  rw [extras,ite_eq_right z]
  refine mem_filter.mpr ⟨mem_image.mpr ⟨p,mem_filter.mpr ⟨m,stamp D top⟩,rfl⟩,?_⟩
  rw [Chrono.fresh,now D τ (inc _ top.1)] at a
  have h := (mem_filter.mp a).2.1.2.1
  omega

end
end VFTEmulators.Aggregate
