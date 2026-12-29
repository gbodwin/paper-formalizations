import PublicGoods.MatrixPrice
set_option autoImplicit false
namespace PublicGoods.Exact
variable {n m : ℕ}

structure Tagged (m n : ℕ) where
  row : Row m
  tag : MatrixQ n

def markedCut (i : Fin m) (rs : List (Tagged m n)) :=
  rs.map (fun r => Tagged.mk (r.row.endpoint i) r.tag) ++
    ((rs.filter (fun r => decide (0 < r.row.coeff i))) ×ˢ
      (rs.filter (fun r => decide (r.row.coeff i < 0)))).map
      (fun a => Tagged.mk (Row.combine a.1.row a.2.row i)
        (blend (a.1.row.coeff i) (-a.2.row.coeff i) a.1.tag a.2.tag))

theorem marked_sub (i : Fin m) (rs : List (Tagged m n)) :
    ∀ r ∈ cut i (rs.map Tagged.row), r ∈ (markedCut i rs).map Tagged.row := by
  simp only [cut,List.forall_mem_append,List.forall_mem_map,Prod.forall,List.mem_product,
    posRows,negRows,List.mem_filter,decide_eq_true_eq]
  simp only [List.mem_map]
  constructor
  · intro r hr
    exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩),rfl⟩
  rintro u v ⟨⟨⟨r,hr,rfl⟩,pr⟩,⟨s,hs,rfl⟩,ps⟩
  refine ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨(r,s),?_,rfl⟩),rfl⟩
  exact List.mem_product.mpr ⟨List.mem_filter.mpr ⟨hr,decide_eq_true pr⟩,
    List.mem_filter.mpr ⟨hs,decide_eq_true ps⟩⟩

def eliminate : List (Fin m) → List (Tagged m n) → List (Tagged m n)
  | [], rs => rs
  | i::ids, rs => eliminate ids (markedCut i rs)

theorem eliminate_positive (ids : List (Fin m)) (rs : List (Tagged m n))
    (h : ∀ r ∈ eliminate ids rs, 0 < r.row.bias) :
    ∃ x : QV m, liftQ x ∈ Box ∧ ∃ z : ℚ, 0 < z ∧ Holds (rs.map Tagged.row) (liftQ x) z := by
  induction ids generalizing rs with
  | nil =>
    obtain ⟨hb,_,_,hr,_⟩ := solution [] (rs.map Tagged.row)
    refine ⟨_,hb,_,?_,hr⟩
    rw [solve]
    dsimp only
    have hm := List.min_mem (by simp : (1 : ℚ) :: (rs.map Tagged.row).map Row.bias ≠ [])
    rcases List.mem_cons.mp hm with he | he
    · rw [he]; exact zero_lt_one
    obtain ⟨u,hu,he⟩ := List.mem_map.mp he
    obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hu
    rw [← he]
    exact h r hr'
  | cons i ids ih =>
    obtain ⟨x,hx,z,hz,hr⟩ := ih (markedCut i rs) h
    obtain ⟨hl,hu,hh⟩ := restore (i := i) (rs := rs.map Tagged.row) (x := x) (z := z)
      (fun r hmem => hr r (marked_sub i rs r hmem))
    refine ⟨_,?_,z,hz,hh⟩
    rw [lift_update]
    exact (extend_point i hx (ids := List.finRange m) (fun j hj =>
      False.elim (hj (List.mem_finRange j))) hl hu).1

def pick (rs : List (Tagged m n)) : MatrixQ n :=
  match rs.find? (fun r => decide (r.row.bias ≤ 0)) with
  | some t => t.tag
  | none => 0

theorem pick_spec (rs : List (Tagged m n)) (h : ¬∀ r ∈ rs, 0 < r.row.bias) :
    ∃ r ∈ rs, r.row.bias ≤ 0 ∧ pick rs = r.tag := by
  unfold pick
  split
  next t ht => exact ⟨t,List.mem_of_find?_eq_some ht,by simpa using List.find?_some ht,rfl⟩
  next he =>
    exact False.elim (h (fun r hr => lt_of_not_ge fun hh =>
      (List.find?_eq_none.mp he r hr) (decide_eq_true hh)))
end PublicGoods.Exact
