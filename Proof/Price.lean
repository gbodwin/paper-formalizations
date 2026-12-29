import Grid
namespace LightEFTSpanners.NativeWeighted.Layers.Exact
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m N q b f : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)}
variable {w : Fin m → ℝ≥0} {A H B : Ids m} {d : Rows n m} {T : Fin (q+1) → Ids m}

open SimpleGraph
def price (p : Ports n m N) (d : Rows n m) (A : Ids m) (b : ℕ) (k : Key N) :=
  (Tariff.lookup d (A.filter fun e => p.key e = k)).1.getD (tiny N b m)
def records (p : Ports n m N) (d : Rows n m) (A : Ids m) (b : ℕ) :=
  write (p.up A) (price p d A b)
open Ports
theorem price_key (h : Layout p G A q) (d : Rows n m) {e : Fin m} (he : e ∈ A) :
    Exact.price p d A b (p.key e) = d.cost e := by
  have hx : A.filter (fun a => p.key a = p.key e) = {e} := by
    ext a
    rw [mem_filter,mem_singleton]
    exact ⟨fun z => h.inj z.1 he z.2,by rintro rfl;exact ⟨he,rfl⟩⟩
  simp [Exact.price,hx,Tariff.lookup_spec,Tariff.answer]

theorem price_inside (h : Layout p G A q) (d : Rows n m) {k : Key N}
    (hk : k ∈ p.inner.edgeSet) :
    Exact.price p d A b k = tiny N b m := by
  have hx : A.filter (fun a => p.key a = k) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨ha,rfl⟩ := mem_filter.mp he
    exact h.diff e ha ((p.inner.mem_edgeSet.mp hk).2)
  simp [Exact.price,hx,Tariff.lookup_spec,Tariff.answer]

theorem good_price (h : Layout p G A q) 
    (hp : ∀ e ∈ A, 0 < d.cost e) : ∀ k ∈ (p.up A).edgeSet, 0 < Exact.price p d A b k := by
  intro k hk
  rw [up,edgeSet_sup,Set.mem_union,LightSpanners.mem_edgeGraph] at hk
  rcases hk with hi|⟨hj,_⟩
  · rw [Exact.price_inside h d hi]
    unfold tiny
    positivity
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    rw [Exact.price_key h d he]
    exact hp _ he

theorem encode_spec (h : Layout p G A q) 
    (hd : Represents d G w A b) (hp : ∀ e ∈ A, 0 < d.cost e) :
    Valid (Exact.records p d A b) ∧ graph (Exact.records p d A b) = p.up A ∧
    (∀ e ∈ A, realWeight (Exact.records p d A b) (p.key e) = (w e:ℝ)) ∧
    LightSpanners.totalWeight p.inner (realWeight (Exact.records p d A b)) ≤ ((N*N:ℕ):ℝ)*tiny N b m ∧ (Exact.records p d A b).length ≤ N*N := by
  obtain ⟨hv,hg,hw,hl⟩ := write_spec _ _ (good_price (b:=b) h hp)
  refine ⟨hv,hg,?_,?_,hl⟩
  · intro e he
    unfold Exact.records
    rw [hw (p.key e) ((p.up A).mem_edgeSet.mpr (up_edge h Subset.rfl he)),Exact.price_key h d he,hd.weight e he]

  · have hsmall : (p.inner.edgeFinset.card:ℝ) ≤ (N:ℝ)*N := by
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
        realWeight (Exact.records p d A b) k = (tiny N b m:ℝ) := by
      unfold Exact.records
      rw [hw _ (edgeSet_mono (show p.inner ≤ p.up A from le_sup_left) hk),Exact.price_inside h d hk]

    rw [LightSpanners.totalWeight_eq_card_mul _ _ _ hconst]
    apply mul_le_mul_of_nonneg_right _ (by unfold tiny;positivity)
    rw [Nat.cast_mul]
    convert hsmall using 3
    all_goals first | exact Subsingleton.elim _ _ | (congr 2; exact Subsingleton.elim _ _)

end LightEFTSpanners.NativeWeighted.Layers.Exact
