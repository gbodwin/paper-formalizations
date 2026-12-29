import PolynomialVFT.Flood
namespace PolynomialVFT
open Finset Relation
namespace Propagation
variable {V : Type} [DecidableEq V]


def extend (adj : Out V) (a : Arc V) := Function.update adj a.1 (a.2 :: adj a.1)
def seed (r : Row V) (a : Arc V) : List (Node V) := if r a.1 then [a.2] else []

def refresh (adj : Out V) (a : Arc V) (m : ℕ) (r : Row V) :=
  flood (extend adj a) (m+1) r (seed r a)

structure Graph (U : Finset (Node V)) (A : Finset (Arc V)) (adj : Out V) : Prop where
  endpoints : A ⊆ U ×ˢ U
  arcs : ∀ x y, y ∈ adj x ↔ (x,y) ∈ A

variable {U : Finset (Node V)} {A : Finset (Arc V)} {adj : Out V}
  {a : Arc V} {s : Node V} {r : Row V}

theorem extend_iff (x y : Node V) :
    y ∈ extend adj a x ↔ (x,y) = a ∨ y ∈ adj x := by
  rcases a with ⟨u,v⟩
  by_cases h : x = u
  · simp [extend,h]
  · simp [extend,h]

theorem Graph.next (g : Graph U A adj) (ha : a ∈ U ×ˢ U) :
    Graph U (insert a A) (extend adj a) :=
  ⟨insert_subset_iff.mpr ⟨ha,g.endpoints⟩,fun x y => by rw [extend_iff,g.arcs,mem_insert]⟩

omit [DecidableEq V] in
theorem Graph.context (g : Graph U A adj) (hs : s ∈ U) :
    Context U adj (connected A s) := by
  constructor
  · intro x hx
    rcases ReflTransGen.cases_tail hx with rfl | ⟨z,_,hz⟩
    · exact hs
    · exact (mem_product.mp (g.endpoints hz)).2
  · intro x hx y hy
    exact hx.tail ((g.arcs x y).mp hy)

theorem pending_seed (g : Graph U A adj) (a : Arc V)
    (hr : ∀ y, r y = true ↔ connected A s y) :
    Pending (extend adj a) (connected (insert a A) s) r (seed r a) := by
  have h (x) (hx : r x = true) : connected (insert a A) s x :=
    ReflTransGen.mono (r := fun x y => (x,y) ∈ A) (p := fun x y => (x,y) ∈ insert a A)
      (fun _ _ hu => mem_insert_of_mem hu) s x ((hr x).mp hx)
  refine ⟨h,?_,?_⟩
  · intro x hx
    unfold seed at hx
    split at hx
    · obtain rfl := List.mem_singleton.mp hx
      exact (h a.1 ‹_›).tail (mem_insert_self _ _)
    · contradiction
  · intro x hx y hy
    rcases extend_iff x y |>.mp hy with rfl | he
    · simp [seed,hx]
    · exact Or.inl ((hr y).mpr (((hr x).mp hx).tail ((g.arcs _ _).mp he)))

theorem deposit (ha : a ∈ U ×ˢ U) (adj : Out V) (r : Row V) :
    (seed r a).length + potential U (extend adj a) r = potential U adj r + 1 := by
  have hx := (mem_product.mp ha).1
  unfold potential
  rw [← add_sum_erase _ _ hx,← add_sum_erase U (fun i => if r i then 0 else (adj i).length) hx]
  have he : (∑ i ∈ U.erase a.1, if r i then 0 else (extend adj a i).length) =
      ∑ i ∈ U.erase a.1, if r i then 0 else (adj i).length := by
    apply sum_congr rfl
    intro i hi
    rw [extend,Function.update_of_ne (mem_erase.mp hi).1]
  rw [he]
  cases hb : r a.1 <;> simp [seed,hb,extend] <;> omega

theorem propagation (g : Graph U A adj) (ha : a ∈ U ×ˢ U) (hs : s ∈ U)
    (hr : ∀ y, r y = true ↔ connected A s y) {m : ℕ} (hm : potential U adj r ≤ m) :
    let z := refresh adj a m r
    (∀ y, z.1 y = true ↔ connected (insert a A) s y) ∧
    z.2 + 6*potential U (extend adj a) z.1 ≤ 6*potential U adj r + 6 := by
  have hg := g.next ha
  have hq := deposit ha adj r
  obtain ⟨h1,h2⟩ := flood_spec (hg.context hs) (m+1) (pending_seed g a hr) (by omega)
  refine ⟨fun y => ⟨h1.sound y,?_⟩,?_⟩
  · intro hp
    induction hp with
    | refl => exact h1.extendsRow s ((hr s).mpr .refl)
    | tail _ he ih => exact h1.closed _ ih _ ((hg.arcs _ _).mpr he)
  · unfold refresh
    omega
end Propagation
end PolynomialVFT
