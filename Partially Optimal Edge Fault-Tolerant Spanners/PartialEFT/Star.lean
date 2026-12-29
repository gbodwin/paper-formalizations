import PartialEFT.Apex
namespace PartialEFT.Suzuki.Return
open scoped Pointwise
open MulAction Incidence Finset
variable {K : Type} [Field K] [CharP K 2] [Finite K] (T : Twist K)

theorem distinct : Function.Injective (pencil T) := by
  intro d e q
  obtain ⟨g,hg,h⟩ := lift T (T.every_ray d)
  have a : g • unit K 1 ∈ pencil T d :=
    ⟨(stabilizer T g hg).1,1,by rw [one_smul,h]⟩
  rw [q] at a
  obtain ⟨_,t,b⟩ := a
  exact (T.unique_ray (h.symm.trans b)).1

noncomputable def graph := flags (ambient T) (axes K 2) (axes K 1)

noncomputable def lines (d : Direction K) : orbit (ambient T) (axes K 2) := by
  refine ⟨pencil T d,?_⟩
  obtain ⟨g,_,h⟩ := all_planes T d
  exact mem_orbit_iff.mpr ⟨g,h⟩

noncomputable def base : orbit (ambient T) (axes K 1) := ⟨_,mem_orbit_self _⟩

theorem exactly (e : orbit (ambient T) (axes K 2,axes K 1))
    (a : (graph T).line e = base T) : ∃ d, (graph T).point e = lines T d := by
  have h : e.val.2 = axes K 1 := congrArg Subtype.val a
  have b : (e.val.1,axes K 1) ∈ orbit (ambient T) (axes K 2,axes K 1) := by
    rw [show (e.val.1,axes K 1) = e.val from Prod.ext rfl h.symm]
    exact e.property
  obtain ⟨d,q⟩ := (closed T _).mp b
  exact ⟨d,Subtype.ext q⟩

theorem hit (d : Direction K) : ∃ e, (graph T).line e = base T ∧ (graph T).point e = lines T d :=
  ⟨⟨(pencil T d,axes K 1),(closed T _).mpr ⟨d,rfl⟩⟩,rfl,rfl⟩

theorem right_regular [Fintype (orbit (ambient T) (axes K 2,axes K 1))]
    [DecidableEq (orbit (ambient T) (axes K 1))] :
    Regular (graph T).line ((Nat.card K)^2+1) := by
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card,← direction_count]
  intro z
  obtain ⟨g,h⟩ := exists_smul_eq (ambient T) (base T) z
  let m := Suzuki.act (ambient T) (axes K 2) (axes K 1) g
  have e : m.right (base T) = z := h
  rw [← e]
  refine (invariant _ _ _ _ m.ln).trans ?_
  exact fiber_count (graph T).line (graph T).point _ (lines T)
    (fun e d h k => (graph T).unique e d k h)
    (fun _ _ q => distinct T (congrArg Subtype.val q)) (exactly T) (hit T)

theorem binary_regular (i : ℕ)
    [Fintype (orbit (ambient (twist i)) (axes (Binary i) 2,axes (Binary i) 1))]
    [DecidableEq (orbit (ambient (twist i)) (axes (Binary i) 1))] :
    Regular (model i (ambient (twist i))).line ((fieldSize i)^2+1) := by
  rw [← binary_card]
  exact right_regular (twist i)

end PartialEFT.Suzuki.Return
