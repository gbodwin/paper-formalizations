import GraphRegularity.Short
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Dynamic
variable {V I : Type} [Fintype V] [Fintype I]

inductive Tree (V : Type)
  | leaf (v : V)
  | fork (l r : Tree V)

def nodes : Tree V → Finset V
  | .leaf v => {v}
  | .fork l r => nodes l ∪ nodes r

def height : Tree V → ℕ
  | .leaf _ => 0
  | .fork l r => max (height l) (height r) + 1

def Valid : Tree V → Prop
  | .leaf _ => True
  | .fork l r => Valid l ∧ Valid r ∧ Disjoint (nodes l) (nodes r)

omit [Fintype V] in
theorem inhabited (t : Tree V) : (nodes t).Nonempty := by
  induction t with
  | leaf v => exact singleton_nonempty _
  | fork l r hl _ => exact hl.mono subset_union_left

def bucket (D : ℕ) (M x : ℝ) : Fin (D+1) :=
  ⟨min D ⌊D * x / M⌋₊,Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem bucket_close (D : ℕ) {M x y : ℝ} (h : 0 ≤ M)
    (hx : 0 ≤ x ∧ x ≤ M) (hy : 0 ≤ y ∧ y ≤ M)
    (he : bucket D M x = bucket D M y) :
    D * |x-y| ≤ M := by
  rcases h.eq_or_lt with h|h
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0,hy0,← h]
  have hval (z : ℝ) (hz : 0 ≤ z ∧ z ≤ M) :
      (bucket D M z).val = ⌊D*z/M⌋₊ := by
    have hu := Nat.floor_mono ((div_le_iff₀ h).mpr
      (mul_le_mul_of_nonneg_left hz.2 (Nat.cast_nonneg (α := ℝ) D)))
    rw [Nat.floor_natCast] at hu
    exact min_eq_right hu
  have hu := congrArg Fin.val he
  rw [hval x hx,hval y hy] at hu
  have h1 := Nat.lt_floor_add_one (D*x/M)
  have h2 := Nat.lt_floor_add_one (D*y/M)
  have h3 := Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg D) hx.1) h.le)
  have h4 := Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg D) hy.1) h.le)
  rw [hu] at h1 h3
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D),← abs_mul,abs_le]
  constructor
  · have hz := (div_le_iff₀ h).mp (show (D*y-D*x)/M ≤ 1 by rw [sub_div]; linarith)
    linarith
  · have hz := (div_le_iff₀ h).mp (show (D*x-D*y)/M ≤ 1 by rw [sub_div]; linarith)
    linarith

variable (g : I → V → ℝ) (D : ℕ)

def code (U S : Finset V) : Fin (Fintype.card V+1) × (I → Fin (D+1)) :=
  (⟨S.card,Nat.lt_succ_of_le S.card_le_univ⟩,
    fun i => bucket D (∑ v ∈ U, g i v) (∑ v ∈ S, g i v))

def shrink (U : Finset V) (F : Finset (Finset V)) : Finset (Finset V) :=
  let keys := F.image (code g D U)
  keys.attach.image fun k =>
    (mem_image.mp (show k.val ∈ F.image (code g D U) from k.property)).choose

theorem shrink_sound (U : Finset V) (F : Finset (Finset V)) :
    shrink g D U F ⊆ F := by
  intro S hs
  obtain ⟨k,_,rfl⟩ := mem_image.mp hs
  exact (mem_image.mp k.property).choose_spec.1

theorem shrink_cover (U : Finset V) (F : Finset (Finset V)) (S : Finset V) (hs : S ∈ F) :
    ∃ T ∈ shrink g D U F, code g D U T = code g D U S := by
  have hk : code g D U S ∈ F.image (code g D U) := mem_image_of_mem _ hs
  let k : ↥(F.image (code g D U)) := ⟨_,hk⟩
  exact ⟨(mem_image.mp hk).choose,mem_image.mpr ⟨k,mem_attach _ _,rfl⟩,
    (mem_image.mp hk).choose_spec.2⟩

theorem shrink_size (U : Finset V) (F : Finset (Finset V)) :
    (shrink g D U F).card ≤ (Fintype.card V+1) * (D+1)^Fintype.card I := by
  apply card_image_le.trans
  rw [card_attach]
  simpa [Fintype.card_prod] using (F.image (code g D U)).card_le_univ

def join (X Y : Finset (Finset V)) :=
  (X ×ˢ Y).image (fun p => p.1 ∪ p.2)

def dp : Tree V → Finset (Finset V)
  | .leaf v => {∅,{v}}
  | .fork l r => shrink g D (nodes l ∪ nodes r) (join (dp l) (dp r))

theorem dp_sound (t : Tree V) : ∀ S ∈ dp g D t, S ⊆ nodes t := by
  induction t with
  | leaf v =>
    intro S hs
    simp [dp] at hs
    rcases hs with rfl|rfl <;> simp [nodes]
  | fork l r hl hr =>
    intro S hs
    rw [dp] at hs
    obtain ⟨⟨X,Y⟩,hxy,rfl⟩ := mem_image.mp (shrink_sound _ _ _ _ hs)
    exact union_subset_union (hl X (mem_product.mp hxy).1) (hr Y (mem_product.mp hxy).2)

theorem dp_size (t : Tree V) :
    (dp g D t).card ≤ (Fintype.card V+1) * (D+1)^Fintype.card I := by
  cases t with
  | leaf v =>
    have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos D) _))
    simp [dp]
    omega
  | fork l r => exact shrink_size _ _ _ _

theorem dp_cover (hg : ∀ i v, 0 ≤ g i v)
    (t : Tree V) (ht : Valid t) (S : Finset V) :
    ∃ T ∈ dp g D t, T.card = (S ∩ nodes t).card ∧
    ∀ i, D * |(∑ v ∈ T, g i v) - ∑ v ∈ S ∩ nodes t, g i v| ≤
      height t * ∑ v ∈ nodes t, g i v := by
  induction t with
  | leaf v =>
    refine ⟨S ∩ nodes (.leaf v),?_,rfl,fun i => by simp [height]⟩
    by_cases h : v ∈ S <;> simp [nodes,dp,h]
  | fork l r hl hr =>
    obtain ⟨vl,vr,dis⟩ := ht
    obtain ⟨X,hx,hcx,ex⟩ := hl vl
    obtain ⟨Y,hy,hcy,ey⟩ := hr vr
    have sx := dp_sound g D l X hx
    have sy := dp_sound g D r Y hy
    have ds : Disjoint X Y := dis.mono sx sy
    have dt : Disjoint (S ∩ nodes l) (S ∩ nodes r) :=
      dis.mono inter_subset_right inter_subset_right
    have hu : X ∪ Y ∈ join (dp g D l) (dp g D r) :=
      mem_image.mpr ⟨(X,Y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
    obtain ⟨T,hT,hcode⟩ := shrink_cover g D (nodes l ∪ nodes r) _ _ hu
    refine ⟨T,hT,?_,fun i => ?_⟩
    · have hc : T.card = (X ∪ Y).card := congrArg (fun p => p.1.val) hcode
      rw [hc,nodes,inter_union_distrib_left,card_union_of_disjoint ds,
        card_union_of_disjoint dt,hcx,hcy]
    · let U := nodes l ∪ nodes r
      have hM : 0 ≤ ∑ v ∈ U, g i v := sum_nonneg fun v _ => hg i v
      have bounds (Z : Finset V) (hz : Z ⊆ U) :
          0 ≤ (∑ v ∈ Z, g i v) ∧ (∑ v ∈ Z, g i v) ≤ ∑ v ∈ U,g i v :=
        ⟨sum_nonneg fun v _ => hg i v,
          sum_le_sum_of_subset_of_nonneg hz fun v _ _ => hg i v⟩
      have hz := bucket_close D hM (bounds T (dp_sound g D (.fork l r) _ hT))
        (bounds (X ∪ Y) (union_subset_union sx sy)) (congrFun (congrArg Prod.snd hcode) i)
      unfold U at hz
      rw [sum_union ds,sum_union dis] at hz
      rw [nodes,inter_union_distrib_left,sum_union dt,sum_union dis,height,Nat.cast_add,Nat.cast_one]
      have hxl := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (le_max_left (height l) (height r)) : (height l:ℝ) ≤ _)
        (sum_nonneg (s := nodes l) fun v _ => hg i v)
      have hyr := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (le_max_right (height l) (height r)) : (height r:ℝ) ≤ _)
        (sum_nonneg (s := nodes r) fun v _ => hg i v)
      have tri (a b c e f : ℝ) : |a - (e+f)| ≤ |a - (b+c)| + (|b-e| + |c-f|) := by
        convert (abs_sub_le a (b+c) (e+f)).trans (add_le_add le_rfl
          (show |b+c-(e+f)| ≤ |b-e|+|c-f| by
            rw [show b+c-(e+f) = b-e+(c-f) by ring]; exact abs_add_le _ _)) using 1
      apply (mul_le_mul_of_nonneg_left (tri _ (∑ v ∈ X,g i v) (∑ v ∈ Y,g i v) _ _)
        (Nat.cast_nonneg D)).trans
      linarith only [hz,ex i,ey i,hxl,hyr]

end GraphRegularity.Dynamic
