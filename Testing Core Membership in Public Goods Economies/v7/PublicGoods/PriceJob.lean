import PublicGoods.GainJob
set_option autoImplicit false
namespace PublicGoods.Exact.Bits
open Economy
variable {n d k b c : ℕ}

def tagged (rs : List (Tagged d n)) : Job d := rs.map fun r => (1,r.row)

def source (rs : List (Tagged d n)) (i : Id (tagged rs)) :=
  rs.get ⟨i.val,by simpa [tagged] using i.isLt⟩

theorem source_get (rs : List (Tagged d n)) (i : Id (tagged rs)) :
    (tagged rs).get i = ((1:ℚ),(source rs i).row) := by
  rcases i with ⟨i,hi⟩
  simp [tagged,source]

def decode (rs : List (Tagged d n)) (t : Ticket (tagged rs)) : MatrixQ n :=
  fun j l => ∑ i, t.w i * (source rs i).tag j l

theorem decoded (rs : List (Tagged d n)) (t : Ticket (tagged rs))
    (S : Finset (Fin n)) (Y : Rows S) :
    price S (decode rs t) Y = ∑ i, (t.w i:ℝ) * price S (source rs i).tag Y := by
  simp only [price_apply,decode,Rat.cast_sum,Rat.cast_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => ∑ l : S,
    (t.w i:ℝ) * (Y j l * ((source rs i).tag j l:ℝ)))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

abbrev priceJob (D : Data n k) (ids : List (Fin n)) (x : QV n) := tagged (grid D ids x)

theorem tagged_unit (rs : List (Tagged d n)) :
    tagged rs = unitJob (rs.map Tagged.row) := by simp [tagged,unitJob,Function.comp_def]

theorem price_legal (D : Data n k) (ids : List (Fin n)) (x : QV n)
    (hn : ids.toFinset.Nonempty) : Legal (priceJob D ids x) := by
  obtain ⟨i,hi⟩ := hn
  rw [priceJob,tagged_unit]
  apply unit_legal
  have hm : diagTag D x i 0 ∈ grid D ids x := List.mem_append_left _
    (List.mem_map.mpr ⟨(i,0),List.mem_product.mpr
      ⟨List.mem_toFinset.mp hi,List.mem_finRange _⟩,rfl⟩)
  exact List.ne_nil_of_mem (List.mem_map_of_mem (f := Tagged.row) hm)

theorem price_reply (D : Data n k) (hd : Valid D) (ids : List (Fin n))
    (x : QV n) (hx : feasibleQ x) (hf : Free ids (liftQ x))
    (hn : ∀ y ∈ Set.Icc 0 (restrict ids.toFinset (liftQ x)), ¬ ∀ i,
      ((economy D hd).project ids.toFinset).u (restrict ids.toFinset (liftQ x)) i <
      ((economy D hd).project ids.toFinset).u y i)
    (t : Ticket (priceJob D ids x)) (h : Verify _ t) :
    ((economy D hd).project ids.toFinset).Multiplier (restrict ids.toFinset (liftQ x))
      (price ids.toFinset (decode (grid D ids x) t)) 0 := by
  let rs := grid D ids x
  let S := ids.toFinset
  have htrack (y : RV (n*n)) (i : Id (tagged rs)) :=
    grid_tracked D hd ids x hf y (source rs i) (List.get_mem _ _)
  have hz : (t.z:ℝ) ≤ 0 := by
    have e (y : RV (n*n)) (v : ℝ) : Primal (priceJob D ids x) y v ↔ y ∈ Box ∧ Holds ((grid D ids x).map Tagged.row) y v := by rw [priceJob,tagged_unit,unit_iff]
    have hh := (e _ _).mp (verified_primal h)
    have hg := (grid_iff _ hd _ _ hf _ _).mp hh.2
    exact le_of_not_gt fun he => no_margin (restrict_box _ ((feasible_iff _).mp hx)) hn
      ⟨_,fromGrid_box _ x hx _ hh.1,fun i j => he.trans_le (hg i j)⟩
  refine ⟨?_,?_,?_⟩
  · intro Y Z hle
    rw [decoded,decoded]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((htrack 0 i).1 hle) (Rat.cast_nonneg.mpr (h.2.2.1 i))
  · rw [decoded]
    have he := congrArg (fun a : ℚ => (a:ℝ)) h.2.2.2.2.1
    simp only [priceJob,source_get,Rat.cast_sum,Rat.cast_mul,Rat.cast_one] at he
    exact (Finset.sum_congr rfl (fun i _ => congrArg ((t.w i : ℝ) * ·) (htrack 0 i).2.1)).trans he
  intro Y hy
  obtain ⟨y,hb,rfl⟩ := grid_surj _ _ hx _ hy
  rw [decoded]
  apply le_trans _ ((certified_bound h hb).trans hz)
  apply Finset.sum_le_sum
  intro i _
  rw [source_get]
  exact mul_le_mul_of_nonneg_left (htrack y i).2.2 (Rat.cast_nonneg.mpr (h.2.2.1 i))

end PublicGoods.Exact.Bits
