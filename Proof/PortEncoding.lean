import EncodeKeys
import PortFront
namespace LightEFTSpanners.NativeWeighted.Layers.Ports
open Finset Raw Raw.Binary SimpleGraph
open scoped NNReal
variable {n m N q b : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)} {A : Ids m}
variable {w : Fin m → ℝ≥0} {d : Rows n m}

instance (p : Ports n m N) (A : Ids m) : DecidableRel (p.up A).Adj := by
  intro x y
  exact decidable_of_iff (p.inner.Adj x y ∨ s(x,y) ∈ A.image p.key ∧ ¬ (s(x,y) : Key N).IsDiag)
    (or_congr Iff.rfl ((LightSpanners.mem_edgeGraph _ _).symm.trans (mem_edgeSet _)))

def low (d : Rows n m) (A : Ids m) : ℚ :=
  if h : (A.image d.cost).Nonempty then (A.image d.cost).min' h else 1
def price (p : Ports n m N) (d : Rows n m) (A : Ids m) (k : Key N) : ℚ :=
  let X := (A.filter (fun e => p.key e = k)).image d.cost
  if h : X.Nonempty then X.min' h else low d A / ((N:ℚ)*N+1)
def records (p : Ports n m N) (d : Rows n m) (A : Ids m) :=
  write (p.up A) (p.price d A)

theorem price_key (h : Layout p G A q) (d : Rows n m) {e : Fin m} (he : e ∈ A) :
    p.price d A (p.key e) = d.cost e := by
  have hx : A.filter (fun a => p.key a = p.key e) = {e} := by
    ext a
    rw [mem_filter,mem_singleton]
    exact ⟨fun z => h.inj z.1 he z.2,by rintro rfl;exact ⟨he,rfl⟩⟩
  simp [price,hx]

theorem price_inside (h : Layout p G A q) (d : Rows n m) {k : Key N}
    (hk : k ∈ p.inner.edgeSet) :
    p.price d A k = low d A / ((N:ℚ)*N+1) := by
  have hx : A.filter (fun a => p.key a = k) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨ha,rfl⟩ := mem_filter.mp he
    exact h.diff e ha ((p.inner.mem_edgeSet.mp hk).2)
  simp [price,hx]

theorem low_attained (d : Rows n m) (ha : A.Nonempty) :
    ∃ e ∈ A, low d A = d.cost e ∧ ∀ j ∈ A, low d A ≤ d.cost j := by
  have hn := ha.image d.cost
  obtain ⟨e,he,hh⟩ := mem_image.mp (min'_mem _ hn)
  unfold low;rw [dite_eq_left hn]
  exact ⟨e,he,hh.symm,fun j hj => min'_le _ _ (mem_image_of_mem d.cost hj)⟩

theorem good_price (h : Layout p G A q) (ha : A.Nonempty)
    (hp : ∀ e ∈ A, 0 < d.cost e) : ∀ k ∈ (p.up A).edgeSet, 0 < p.price d A k := by
  intro k hk
  rw [up,edgeSet_sup,Set.mem_union,LightSpanners.mem_edgeGraph] at hk
  rcases hk with hi|⟨hj,_⟩
  · obtain ⟨e,he,hl,_⟩ := low_attained d ha
    rw [price_inside h d hi,hl]
    exact div_pos (hp e he) (by positivity)
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    rw [price_key h d he]
    exact hp _ he

theorem encode_spec (h : Layout p G A q) (ha : A.Nonempty)
    (hd : Represents d G w A b) (hp : ∀ e ∈ A, 0 < d.cost e) :
    Valid (p.records d A) ∧ graph (p.records d A) = p.up A ∧
    Prices p A w (realWeight (p.records d A)) ∧ (p.records d A).length ≤ N*N := by
  obtain ⟨hv,hg,hw,hl⟩ := write_spec _ _ (good_price h ha hp)
  refine ⟨hv,hg,⟨fun e he => real_pos hv e (by rw [hg];exact he),?_,?_⟩,hl⟩
  · intro e he
    unfold records
    rw [hw (p.key e) ((p.up A).mem_edgeSet.mpr (up_edge h Subset.rfl he)),price_key h d he,hd.weight e he]
    exact ⟨le_rfl,le_mul_of_one_le_left (by positivity) (by norm_num)⟩
  · intro e he
    have hsmall : (p.inner.edgeFinset.card:ℝ) ≤ (N:ℝ)*N := by
      have hh : p.inner.edgeFinset ⊆ (catalog N).toFinset := by
        intro k _
        obtain ⟨x,y⟩ := k
        exact List.mem_toFinset.mpr (List.mem_dedup.mpr
          (List.mem_map.mpr ⟨(x,y),List.mem_product.mpr ⟨by simp,by simp⟩,rfl⟩))
      have hlen : (catalog N).length ≤ N*N := by
        unfold catalog
        apply le_trans (List.dedup_sublist _).length_le
        rw [List.length_map]
        exact (List.length_product (List.finRange N) (List.finRange N)).trans_le (by simp)
      exact_mod_cast (card_le_card hh).trans ((List.toFinset_card_le _).trans hlen)
    have hconst (k) (hk : k ∈ p.inner.edgeSet) :
        realWeight (p.records d A) k = (low d A:ℝ)/((N:ℝ)*N+1) := by
      unfold records
      rw [hw _ (edgeSet_mono (show p.inner ≤ p.up A from le_sup_left) hk),price_inside h d hk]
      push_cast; rfl
    obtain ⟨_,_,_,hmin⟩ := low_attained d ha
    have hle : (low d A:ℝ) ≤ w e := by rw [← hd.weight _ he];exact_mod_cast hmin e he
    rw [LightSpanners.totalWeight_eq_card_mul _ _ _ hconst]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm (w e:ℝ)]
    apply le_trans (mul_le_mul_of_nonneg_left hle (by positivity))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    convert hsmall.trans (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num)) using 3
    all_goals first | exact Subsingleton.elim _ _ | (congr 2; exact Subsingleton.elim _ _)

end LightEFTSpanners.NativeWeighted.Layers.Ports
