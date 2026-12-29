import MLWAS.GroupMoves
namespace MLWAS.Continuous.Cut
open Finset
noncomputable section
open scoped Classical
open Pack
open Repair (hubBits)
variable {V : Type} [Fintype V] {G : Continuous.Graph V} {K H : Edges V}
  {x y z : V} {e : Sym2 V} {d i : ℝ} {S Z : Finset V} {D : Trip G} {T : Finset (Trip G)}
variable {p : Move V}

def choice (G : Graph V) (S : Finset V) (H : Edges V) (o : OptionId V) : Move V :=
  .inr (o,localSet G S H o.1)

def charge (G : Graph V) (S : Finset V) (K : Edges V) (Z : Finset V) : ℕ :=
  (∑ _ ∈ Z, Fintype.card V) + ∑ o ∈ options (keep K Z) G, base (choice G S (keep K Z) o)

def participation (G : Graph V) (S : Finset V) (K : Edges V) (Z : Finset V) :=
  ∑ e ∈ keep K Z, (localSet G S (keep K Z) e).card

theorem charge_eq (G : Graph V) (S : Finset V) (K : Edges V) (Z : Finset V) :
    charge G S K Z = Fintype.card V * Z.card + 4*levels G*participation G S K Z := by
  unfold charge participation options
  rw [sum_product,sum_const,smul_eq_mul,mul_comm Z.card,mul_sum]
  congr 1
  apply sum_congr rfl
  intro e _
  simp only [choice,base,sum_const,card_range,smul_eq_mul]
  ring

theorem enough (ok : Spans G K (2*G.W) S) (m : D ∈ demand G S) (Z : Finset V) :
    1 ≤ (∑ z ∈ Z, value (.inl z) D) +
      ∑ o ∈ options (keep K Z) G, value (choice G S (keep K Z) o) D := by
  obtain ⟨_,hx,hy,_⟩ := mem_filter.mp m
  obtain ⟨_,r,t⟩ := ok.2 _ hx _ hy _ D.path
  rcases residual (D:=D) ok.1 ⟨_,t,r⟩ Z with ⟨z,hz,h⟩|w
  · apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => value_pos _ _)
    apply le_trans _ (single_le_sum (f:=fun z => value (.inl z) D)
      (fun _ _ => value_pos _ _) hz)
    simp [value,wins,h,step]
  apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => value_pos _ _) 
  obtain ⟨W,sub,j,lt,lo,c⟩ := local_options ((filter_subset ..).trans ok.1) m w
  let U := W ×ˢ ({j} : Finset ℕ)
  have inc : U ⊆ options (keep K Z) G := fun _ g => mem_product.mpr
    ⟨sub (mem_product.mp g).1,mem_range.mpr (by rw [mem_singleton.mp (mem_product.mp g).2]; exact lt)⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => value_pos _ _))
  apply le_trans _ (sum_le_sum (f:=fun _ => 1/(scale j:ℝ)) (fun o ho => ?_))
  · rw [sum_const,nsmul_eq_mul,mul_one_div,one_le_div (by unfold scale; positivity)]
    simpa [U] using (Nat.cast_le (α:=ℝ)).mpr lo
  · obtain ⟨e,k⟩ := o
    obtain ⟨he,hk⟩ := mem_product.mp ho
    obtain rfl := mem_singleton.mp hk
    have win : wins (choice G S (keep K Z) (e,k)) D := c _ he
    rw [value,ite_eq_left win]
    exact le_rfl

theorem density_bound (ok : Spans G K (2*G.W) S) (m : T ⊆ demand G S) (best : Best T p)
    (Z : Finset V) : (T.card:ℝ) ≤ score T p * charge G S K Z := by
  have h := sum_le_sum (s:=T) fun D hd => enough ok (m hd) Z
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_comm,
    sum_comm (s:=T)] at h
  apply h.trans
  unfold charge
  rw [Nat.cast_add,Nat.cast_sum,Nat.cast_sum,mul_add,mul_sum,mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro z _
    exact credit best (.inl z) (mem_union_left _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩))
  apply sum_le_sum
  intro o ho
  refine credit best (choice G S (keep K Z) o) (mem_union_right _ (mem_image.mpr
    ⟨(o,localSet G S (keep K Z) o.1),mem_product.mpr ⟨?_,mem_univ _⟩,rfl⟩))
  obtain ⟨a,b⟩ := mem_product.mp ho
  exact mem_product.mpr ⟨ok.1 (mem_filter.mp a).1,b⟩

end
end MLWAS.Continuous.Cut

