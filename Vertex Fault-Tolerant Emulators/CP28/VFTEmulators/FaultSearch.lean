import Mathlib.Data.Fintype.Card
import VFTEmulators.Expansion

namespace VFTEmulators
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] {G H : Graph V} {x y : V}
  {t n f k : ℕ} {F A S : Finset V}

def interior (S : Finset V) (x y : V) := S \ {x,y}

def shortest (G H : Graph V) (x y : V) (F : Finset V) (t : ℕ) (S : Finset V) :=
  ∃ n : ℕ, cost G H unitW F x y = n ∧ n ≤ t ∧ Trace (leg G H) x y n S ∧ Disjoint S F

theorem short_iff :
    cost G H unitW F x y ≤ t ↔ ∃ S, shortest G H x y F t S := by
  constructor
  · intro h
    obtain ⟨n,he,hn,S,p,hf⟩ := short_expansion h
    exact ⟨S,n,he,hn,p,hf⟩
  · rintro ⟨_,n,he,hn,_⟩
    rw [he]
    exact_mod_cast hn

theorem advance (hxy : x ≠ y) (he : ¬Adj H x y) (h : shortest G H x y F t S) :
    F.card < (F ∪ interior S x y).card ∧ (interior S x y).card ≤ t-1 := by
  obtain ⟨n,_,hn,p,hd⟩ := h
  have hh := leg_info p
  have hsub : ({x,y} : Finset V) ⊆ S := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hh.1
    · exact hh.2.1
  have hc := card_sdiff_add_card_eq_card hsub
  rw [card_pair hxy] at hc
  refine ⟨?_, by unfold interior; omega⟩
  apply card_lt_card
  apply (ssubset_iff_of_subset subset_union_left).mpr
  cases p with
  | nil => contradiction
  | @cons _ z _ _ _ U T e _ =>
    have hz := (hop_info e.2).2.1
    have hzy : z ≠ y := fun h => he (h ▸ e.1)
    have hm : z ∈ U ∪ T := mem_union_left _ hz
    exact ⟨z,mem_union_right _ (mem_sdiff.mpr ⟨hm,by simp [Ne.symm e.1.1,hzy]⟩),
      disjoint_left.mp hd hm⟩

theorem charged (h : shortest G H x y F t S) (hx : x ∉ A) (hy : y ∉ A)
    (long : ¬cost G H unitW A x y ≤ t) :
    (A \ (F ∪ interior S x y)).card < (A \ F).card := by
  obtain ⟨n,_,hn,p,hd⟩ := h
  have ha : ¬Disjoint S A := by
    intro d
    exact long ((leg_realize p d).trans (by exact_mod_cast hn))
  obtain ⟨z,hz,hza⟩ := not_disjoint_iff.mp ha
  have zx : z ≠ x := fun he => hx (he ▸ hza)
  have zy : z ≠ y := fun he => hy (he ▸ hza)
  apply card_lt_card
  apply (ssubset_iff_of_subset (sdiff_subset_sdiff Subset.rfl subset_union_left)).mpr
  exact ⟨z,mem_sdiff.mpr ⟨hza,disjoint_left.mp hd hz⟩,fun hm =>
    (mem_sdiff.mp hm).2 (mem_union_right _ (mem_sdiff.mpr ⟨hz,by simp [zx,zy]⟩))⟩

/- At most one expanded shortest-walk choice per unit of fuel. -/
open scoped Classical in
def search (G H : Graph V) (x y : V) (t : ℕ) : ℕ → Finset V → Finset V
  | 0, F => F
  | fuel+1, F =>
    if h : ∃ S, shortest G H x y F t S then
      search G H x y t fuel (F ∪ interior h.choose x y)
    else F

variable [Fintype V]
local notation "N" => Fintype.card V

theorem search_done (hxy : x ≠ y) (he : ¬Adj H x y) (fuel : ℕ)
    (enough : N < F.card + fuel) (hx : x ∉ F) (hy : y ∉ F) :
    let R := search G H x y t fuel F
    x ∉ R ∧ y ∉ R ∧ ¬cost G H unitW R x y ≤ t := by
  induction fuel generalizing F with
  | zero =>
    have := F.card_le_univ
    omega
  | succ i ih =>
    rw [search]
    split
    · rename_i h
      have a := (advance hxy he h.choose_spec).1
      apply ih
      · omega
      · simp [interior,hx]
      · simp [interior,hy]
    · rename_i h
      exact ⟨hx,hy,mt short_iff.mp h⟩

omit [Fintype V] in
theorem search_bound (hxy : x ≠ y) (he : ¬Adj H x y) (fuel : ℕ)
    (hx : x ∉ A) (hy : y ∉ A) (long : ¬cost G H unitW A x y ≤ t) :
    (search G H x y t fuel F).card ≤ F.card + (t-1)*(A \ F).card := by
  induction fuel generalizing F with
  | zero => rw [search]; omega
  | succ i ih =>
    rw [search]
    split
    · rename_i h
      have h1 := (advance hxy he h.choose_spec).2
      have h2 := charged h.choose_spec hx hy long
      have h3 := Nat.mul_le_mul_left (t-1) h2
      rw [Nat.mul_succ] at h3
      have h4 := card_union_le F (interior h.choose x y)
      exact (ih (F := F ∪ interior h.choose x y)).trans (by omega)
    · omega

open scoped Classical in
def findFaultSet (G H : Graph V) (x y : V) (k f : ℕ) : Bool :=
  if Adj H x y then false
  else decide ((search G H x y (2*k-1) (N+1) ∅).card ≤ (2*k-2)*f)

theorem lemma_4_2 (hxy : x ≠ y)
    (close : ∀ F : Finset V, F.card ≤ (2*k-2)*f → x ∉ F → y ∉ F →
      cost G H unitW F x y ≤ (↑(2*k-1 : ℕ))) :
    findFaultSet G H x y k f = false := by
  unfold findFaultSet
  split
  · rfl
  rename_i he
  have d := search_done (G := G) (F := ∅) (t := 2*k-1) hxy he (N+1)
    (by simp) (by simp) (by simp)
  exact decide_eq_false (fun h => d.2.2 (close _ h d.1 d.2.1))

theorem lemma_4_3 (g : Adj G x y) (hk : 1 ≤ k) (ha : A.card ≤ f)
    (hx : x ∉ A) (hy : y ∉ A) (long : ¬cost G H unitW A x y ≤ (↑(2*k-1 : ℕ))) :
    findFaultSet G H x y k f = true := by
  unfold findFaultSet
  split
  · rename_i e
    have h : 1 ≤ 2*k-1 := by omega
    have h1 : cost G H unitW A x y ≤ 1 :=
      (edge _ hx hy e).trans (edge unitW hx hy g)
    exact False.elim (long (h1.trans (by exact_mod_cast h)))
  rename_i he
  apply decide_eq_true
  have h := search_bound (F := ∅) g.1 he (N+1) hx hy long
  simpa [Nat.sub_sub] using h.trans (by
    simp only [card_empty,zero_add,sdiff_empty]
    exact Nat.mul_le_mul_left _ ha)

end
end VFTEmulators
