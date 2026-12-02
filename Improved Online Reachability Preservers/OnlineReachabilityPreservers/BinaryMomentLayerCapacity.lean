import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.SymmDiff
import OnlineReachabilityPreservers.PrimeMomentFullRows

/-! The finite layer test in characteristic two and its packing bound. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped symmDiff

/-- When each element is its own negative, the finite test amounts to excluding
zero sums on nonempty even sets of layer indices through the cutoff. -/
theorem momentLayerSeparatingThrough_iff_even_sums {R : Type*} [AddCommGroup R]
    {layers cutoff : ℕ} {layer : Fin layers → R} (neg_eq : ∀ a : R, -a = a) :
    MomentLayerSeparatingThrough layer cutoff ↔
      ∀ endpoints : Finset (Fin layers), endpoints.Nonempty → Even endpoints.card →
        endpoints.card ≤ cutoff → (∑ i ∈ endpoints, layer i) ≠ 0 := by
  classical
  constructor
  · intro separates endpoints present even room
    obtain ⟨m,even⟩ := even
    have positive := card_pos.mpr present
    let d := 2*m-2
    have length : endpoints.card = d+2 := by dsimp [d]; omega
    let order := endpoints.orderEmbOfFin length
    let slot : Fin m ↪ Fin (d+1) :=
      ⟨fun i => ⟨2*i.val,by have fit := i.isLt; omega⟩,
        fun i j same => Fin.ext (by have eq := congrArg Fin.val same; dsimp at eq; omega)⟩
    let selected := univ.map slot
    have first : 0 ∈ selected := by
      have mPos : 0 < m := by omega
      exact mem_map.mpr ⟨⟨0,mPos⟩,mem_univ _,Fin.ext rfl⟩
    have nonconsecutive (i : Fin d) : i.castSucc ∈ selected → i.succ ∉ selected := by
      intro left right
      obtain ⟨a,_,leftEq⟩ := mem_map.mp left
      obtain ⟨b,_,rightEq⟩ := mem_map.mp right
      have firstEq : 2*a.val = i.val := congrArg Fin.val leftEq
      have secondEq : 2*b.val = i.val+1 := congrArg Fin.val rightEq
      omega
    let pair : Fin m × Fin 2 ≃ Fin (d+2) :=
      finProdFinEquiv.trans (finCongr (by omega))
    have start (i : Fin m) : pair (i,0) = (slot i).castSucc := Fin.ext (Nat.zero_add _)
    have finish (i : Fin m) : pair (i,1) = (slot i).succ :=
      Fin.ext (Nat.add_comm 1 _)
    have same :
        (∑ j ∈ endpoints, layer j) = ∑ i ∈ selected, (layer (order i.succ)-layer (order i.castSucc)) := by
      rw [← endpoints.map_orderEmbOfFin_univ length, sum_map]
      change (∑ j, layer (order j)) = _
      rw [← Equiv.sum_comp pair (fun j => layer (order j)), Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, start, finish, selected, sum_map, sub_eq_add_neg, neg_eq]
      exact sum_congr rfl (fun i _ => add_comm _ _)
    exact same ▸ separates d (length ▸ room) order order.strictMono selected first nonconsecutive
  · intro separated d room x increases selected first nonconsecutive
    have cannot {i j : Fin (d+1)} (onI : i ∈ selected) (onJ : j ∈ selected)
        (next : j.val = i.val+1) : False := by
      let slot : Fin d := ⟨i.val,by have fit := j.isLt; omega⟩
      have start : slot.castSucc = i := Fin.ext rfl
      have finish : slot.succ = j := Fin.ext next.symm
      exact nonconsecutive slot (start.symm ▸ onI) (finish.symm ▸ onJ)
    let endpoint (i : selected × Bool) : Fin (d+2) :=
      if i.2 then i.1.val.succ else i.1.val.castSucc
    have different : Function.Injective endpoint := by
      rintro ⟨i,a⟩ ⟨j,b⟩ equal
      cases a <;> cases b
      · have same : i.val.val = j.val.val := congrArg (fun z : Fin (d+2) => z.val) equal
        exact Prod.ext (Subtype.ext (Fin.ext same)) rfl
      · have next : i.val.val = j.val.val+1 := congrArg (fun z : Fin (d+2) => z.val) equal
        exact (cannot j.property i.property next).elim
      · have next : j.val.val = i.val.val+1 := (congrArg (fun z : Fin (d+2) => z.val) equal).symm
        exact (cannot i.property j.property next).elim
      · have same : i.val.val+1 = j.val.val+1 := congrArg (fun z : Fin (d+2) => z.val) equal
        exact Prod.ext (Subtype.ext (Fin.ext (Nat.succ.inj same))) rfl
    let indices : selected × Bool ↪ Fin layers := ⟨x ∘ endpoint,increases.injective.comp different⟩
    let endpoints := univ.map indices
    have cardinality : endpoints.card = selected.card*2 := by simp [endpoints,Fintype.card_prod]
    have present : endpoints.Nonempty := ⟨indices (⟨0,first⟩,false),mem_map.mpr ⟨_,mem_univ _,rfl⟩⟩
    have even : Even endpoints.card := by rw [cardinality]; exact ⟨selected.card,by omega⟩
    have fits : endpoints.card ≤ cutoff := by
      have count := Fintype.card_le_of_injective endpoint different
      simpa [endpoints,Fintype.card_fin] using count.trans (by simpa using room)
    have same : (∑ j ∈ endpoints, layer j) = ∑ i ∈ selected, (layer (x i.succ)-layer (x i.castSucc)) := by
      dsimp only [endpoints]
      rw [sum_map,Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      let f (i : Fin (d+1)) := layer (x i.succ)+layer (x i.castSucc)
      change (∑ i : selected, f i.val) = _
      rw [Finset.sum_coe_sort selected f]
      simp only [f,sub_eq_add_neg,neg_eq]
    exact same ▸ separated endpoints present even fits

/-- If a layer encoding passes the test through 2s, the sums on its
s-element subsets are all distinct. -/
theorem MomentLayerSeparatingThrough.injOn_subset_sum {R : Type*} [Ring R] [CharP R 2]
    {layers cutoff s : ℕ} {layer : Fin layers → R} (separates : MomentLayerSeparatingThrough layer cutoff)
    (room : 2*s ≤ cutoff) :
    Set.InjOn (fun A : Finset (Fin layers) => ∑ i ∈ A, layer i)
      ((univ : Finset (Fin layers)).powersetCard s : Set (Finset (Fin layers))) := by
  classical
  intro A aOn B bOn equal
  by_contra different
  have aSize := (mem_powersetCard.mp aOn).2
  have bSize := (mem_powersetCard.mp bOn).2
  let D := A ∆ B
  have disjoint : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    exact fun i onA onB => (mem_sdiff.mp onA).2 (mem_sdiff.mp onB).1
  have diffSize : (A \ B).card = (B \ A).card := by
    have left := card_sdiff_add_card_eq_card (inter_subset_left (s₂ := B) (s₁ := A))
    have right := card_sdiff_add_card_eq_card (inter_subset_right (s₂ := B) (s₁ := A))
    rw [sdiff_inter_self_left] at left
    rw [sdiff_inter_self_right] at right
    omega
  have count : D.card = (A \ B).card+(B \ A).card := card_union_of_disjoint disjoint
  have even : Even D.card := ⟨(A \ B).card,by omega⟩
  have fits : D.card ≤ cutoff := by
    have atMost := card_le_card (sdiff_subset (s := A) (t := B))
    omega
  have present : D.Nonempty := Finset.symmDiff_nonempty.mpr different
  have left := sum_inter_add_sum_sdiff A B layer
  have right := sum_inter_add_sum_sdiff B A layer
  rw [inter_comm B A] at right
  have shared : (∑ i ∈ A \ B, layer i) = ∑ i ∈ B \ A, layer i :=
    add_left_cancel (left.trans (equal.trans right.symm))
  have zero : (∑ i ∈ D, layer i) = 0 := by
    change (∑ i ∈ (A \ B) ∪ (B \ A), layer i) = 0
    rw [sum_union disjoint,shared,CharTwo.add_self_eq_zero]
  exact ((momentLayerSeparatingThrough_iff_even_sums CharTwo.neg_eq).mp separates D present even fits) zero

/-- A complete binary moment block free of full bridges through 2s
has at most as many s-subsets of layers as field elements. -/
theorem binary_moment_rows_choose_le_card {F : Type*} [Field F] [CharP F 2] [Fintype F]
    [DecidableEq F] {layers slopes k cutoff s : ℕ} (two : 2 ≤ k) (twoSlopes : 2 ≤ slopes)
    (room : 2*s ≤ cutoff) (layer : Fin layers → F) (slope : Fin slopes → F)
    (injective : Function.Injective slope)
    (free : BridgeFree (SourceAudit.BeforeIn (fun i : Fin slopes × (Fin (k-1) → F) =>
      momentRow layer (slope i.1,i.2))) cutoff) :
    layers.choose s ≤ Fintype.card F := by
  classical
  have separates := moment_layer_test_of_rows_free_through two twoSlopes layer slope
    (fun i j different => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (injective.ne different.symm))) free
  let subsets := (univ : Finset (Fin layers)).powersetCard s
  have bound := Fintype.card_le_of_injective (fun A : subsets => ∑ i ∈ A.val, layer i)
    (fun A B equal => Subtype.ext (separates.injOn_subset_sum room A.property B.property equal))
  simpa only [subsets,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin] using bound

end OnlineReachabilityPreservers
