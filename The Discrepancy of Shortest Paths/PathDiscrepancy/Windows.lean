import PathDiscrepancy.ExactRows
import PathDiscrepancy.Normalized

/-! New §8 argument. Restrict the signing to an interior quarter and count
pairs that straddle this window. Rows are still indexed by the original path. -/
namespace PathDiscrepancy.Window
open Finset
variable {V I : Type*} [DecidableEq V] {P : Finset I} {S : Finset V}
variable {row : I → Finset V} {l : V → ℕ} {d D : ℕ}

def band (l : V → ℕ) (a d : ℕ) (S : Finset V) := S.filter (fun x => a ≤ l x ∧ l x < a+d)
def center (l : V → ℕ) (d : ℕ) (row : I → Finset V) (i : I) := band l d d (row i)
def tags (l : V → ℕ) (d : ℕ) (row : I → Finset V) (i : I) :=
  (band l 0 d (row i)) ×ˢ (band l (3*d) d (row i))

theorem band_count (h : LayeredInput P S row l (4*d) D)
    {i : I} (hi : i ∈ P) (a : ℕ) (ha : a+d ≤ 4*d) :
    (band l a d (row i)).card = d := by
  have eq : (band l a d (row i)).image l = (range d).image (fun j => a+j) := by
    ext b
    constructor
    · intro hb
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
      have r := (mem_filter.mp hv).2
      exact mem_image.mpr ⟨l v-a,mem_range.mpr (by omega),by omega⟩
    intro hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have jd := mem_range.mp hj
    have m : a+j ∈ (row i).image l := by rw [h.all_levels hi]; exact mem_range.mpr (by omega)
    obtain ⟨v,hv,eq⟩ := mem_image.mp m
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,by omega⟩,eq⟩
  have inj : Set.InjOn l (band l a d (row i)) :=
    fun x hx y hy => h.inj i hi x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  rw [← card_image_of_injOn inj,eq,card_image_of_injective _ (fun _ _ => Nat.add_left_cancel),
    card_range]

theorem tag_count (h : LayeredInput P S row l (4*d) D)
    {i : I} (hi : i ∈ P) : (tags l d row i).card = d^2 := by
  rw [tags,card_product,band_count h hi 0 (by omega),band_count h hi (3*d) (by omega),pow_two]

theorem tag_unique (h : LayeredInput P S row l (4*d) D)
    {i j : I} (hi : i ∈ P) (hj : j ∈ P) {e : V × V}
    (u : e ∈ tags l d row i) (v : e ∈ tags l d row j) : i = j := by
  classical
  obtain ⟨x,y⟩ := e
  obtain ⟨mx,_,lx⟩ := mem_filter.mp (mem_product.mp u).1
  obtain ⟨my,ly,_⟩ := mem_filter.mp (mem_product.mp u).2
  have nx := (mem_filter.mp (mem_product.mp v).1).1
  have ny := (mem_filter.mp (mem_product.mp v).2).1
  by_contra ne
  have two : 2 ≤ gram P (bitMatrix row) x y := by
    have sub : ({i,j} : Finset I) ⊆ P := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
    unfold gram
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (by intros; omega))
    simp [ne,bitMatrix,mx,my,nx,ny]
  have bad := (Nat.mul_le_mul_left _ two).trans (h.pair i hi x mx y my)
  change l x < 0+d at lx
  change 3*d ≤ l y at ly
  unfold gap at bad
  omega

end PathDiscrepancy.Window
