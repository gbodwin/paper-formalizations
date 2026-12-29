import PublicGoods.BitContract
set_option autoImplicit false
namespace PublicGoods.Exact.Bits
open Economy
variable {n k b : ℕ}

def caps (ids : List (Fin n)) (c : QV n) : List (Row n) :=
  (List.finRange n).map (ceilingRow (fun j => if j ∈ ids then c j else 0))

theorem caps_iff (ids : List (Fin n)) (c : QV n) (hc : feasibleQ c) (x : RV n) (hx : x ∈ Box) :
    Holds (caps ids c) x 0 ↔ x ≤ liftQ c ∧ Free ids x := by
  simp only [Holds,caps,List.forall_mem_map,List.mem_finRange,true_implies,ceiling_eval,sub_nonneg]
  constructor
  · intro h
    have hf : Free ids x := fun j hj => le_antisymm (by simpa [liftQ,hj] using h j) (hx.1 j)
    refine ⟨fun j => ?_,hf⟩
    by_cases he : j ∈ ids
    · simpa [liftQ,he] using h j
    rw [hf j he]
    exact ((feasible_iff _).mp hc).1 j
  rintro ⟨hl,hf⟩ j
  by_cases he : j ∈ ids
  · simpa [liftQ,he] using hl j
  simp [liftQ,he,hf j he]

def gainJob (D : Data n k) (a c : QV n) (ids : List (Fin n)) : Job n :=
  unitJob (rows D (payQ D a) ids) ++ hardJob (caps ids c)

theorem gain_eq (D : Data n k) (a c : QV n) (ids : List (Fin n)) (hc : feasibleQ c)
    (x : RV n) (z : ℝ) :
    Primal (gainJob D a c ids) x z ↔ x ∈ Set.Icc 0 (liftQ c) ∧ Free ids x ∧
      ∀ i ∈ ids, z + pay D (liftQ a) i ≤ pay D x i := by
  rw [gainJob,mixed_iff,gain_iff]
  constructor
  · rintro ⟨hx,hu,hf⟩
    obtain ⟨hl,hs⟩ := (caps_iff ids c hc x hx).mp hf
    exact ⟨⟨hx.1,hl⟩,hs,hu⟩
  rintro ⟨hb,hf,hu⟩
  have hx : x ∈ Box := ⟨hb.1,hb.2.trans ((feasible_iff _).mp hc).2⟩
  exact ⟨hx,hu,(caps_iff ids c hc x hx).mpr ⟨hb.2,hf⟩⟩

theorem gain_legal (D : Data n k) (a c : QV n) (ids : List (Fin n)) (hc : feasibleQ c)
    (hne : ids ≠ []) : Legal (gainJob D a c ids) := by
  obtain ⟨hb,hf,hr,_⟩ := stage_optimal D a c ids hc
  refine ⟨⟨_,_,(gain_eq _ _ _ _ hc _ _).mpr ⟨hb,hf,(gain_iff _ _ _ _ _).mp hr⟩⟩,?_⟩
  have h : rows D (payQ D a) ids ≠ [] := by
    intro e
    have hlen := rows_length D (payQ D a) ids
    rw [e,List.length_nil] at hlen
    exact (Nat.mul_pos (List.length_pos_of_ne_nil hne) (Nat.succ_pos _)).ne hlen
  obtain ⟨r,hr'⟩ := List.exists_mem_of_ne_nil _ h
  exact ⟨(1,r),List.mem_append_left _ (List.mem_map.mpr ⟨r,hr',rfl⟩),rfl⟩

theorem gain_reply (D : Data n k) (hd : Valid D) (a : QV n) (ha : feasibleQ a)
    (ids : List (Fin n)) [Nonempty ids.toFinset] {u : Ticket (gainJob D a a ids)}
    (h : Verify _ u) :
    let S := ids.toFinset
    let F := (economy D hd).project S
    let t := restrict S (pay D (liftQ a))
    let y := restrict S (liftQ u.x)
    feasibleQ u.x ∧ Free ids (liftQ u.x) ∧
      F.Opt (restrict S (liftQ a)) t y ∧ F.gain t y = u.z := by
  let S := ids.toFinset
  let F := (economy D hd).project S
  let t := restrict S (pay D (liftQ a))
  let y := restrict S (liftQ u.x)
  have hS (i : Fin n) : i ∈ S ↔ i ∈ ids := List.mem_toFinset
  obtain ⟨hx,hs,hr⟩ := (gain_eq _ _ _ _ ha _ _).mp (verified_primal h)
  have hb : y ∈ Set.Icc 0 (restrict S (liftQ a)) := ⟨fun i => hx.1 i,fun i => hx.2 i⟩
  have hpad : pad S y = liftQ u.x := pad_restrict S
    (fun i hi => hs i (fun h' => hi ((hS i).mpr h')))
  have hlo : (u.z : ℝ) ≤ F.gain t y := by
    apply (Finset.le_inf'_iff _ _).mpr
    intro i _
    change (u.z : ℝ) ≤ pay D (pad S y) i.val - pay D (liftQ a) i.val
    rw [hpad]
    exact le_sub_iff_add_le.mpr (hr i.val ((hS _).mp i.prop))
  have hhi (v : Vec S) (hh : v ∈ Set.Icc 0 (restrict S (liftQ a))) : F.gain t v ≤ u.z := by
    refine optimal h ((gain_eq _ _ _ _ ha _ _).mpr ⟨pad_le S ((feasible_iff _).mp ha).1 hh,
      fun i hi => pad_sup S v i (fun h' => hi ((hS _).mp h')),?_⟩)
    intro j hj
    exact le_sub_iff_add_le.mp (F.gain_le t v ⟨j,(hS _).mpr hj⟩)
  exact ⟨h.1,hs,⟨hb,fun v hh => (hhi v hh).trans hlo⟩,le_antisymm (hhi y hb) hlo⟩

def gainWidth (n b : ℕ) := b + evalWidth n b b + 1

theorem caps_width {c : QV n} (hc : ∀ i, Small b (c i)) (ids : List (Fin n)) :
    ∀ r ∈ caps ids c, Sized b r := by
  rw [caps,List.forall_mem_map]
  intro i _
  simp only [Sized,ceilingRow]
  constructor
  · split
    · exact hc _
    exact Small.zero _
  intro j
  split
  · exact (Small.one _).neg
  exact Small.zero _

theorem gain_width {D : Data n k} {a c : QV n} (h : Input b D a)
    (hc : ∀ i, Small b (c i)) (ids : List (Fin n)) :
    light (gainJob D a c ids) (gainWidth n b) ∧
      (gainJob D a c ids).length = ids.length*(k+1)+n := by
  constructor
  · simp only [light,gainJob,unitJob,hardJob,List.forall_mem_append,List.forall_mem_map,
      rows,Prod.forall,List.mem_product]
    refine ⟨fun i l _ => ⟨Small.one _,((h.1 i l).1.sub (pay_width h.1 h.2 i)),
      fun j => ((h.1 i l).2 j).mono (by unfold gainWidth; omega)⟩,?_⟩
    intro r hr
    obtain ⟨hu,hv⟩ := caps_width hc ids r hr
    have ha : b ≤ gainWidth n b := by unfold gainWidth; omega
    exact ⟨Small.zero _,hu.mono ha,fun j => (hv j).mono ha⟩
  simp only [gainJob,unitJob,hardJob,List.length_append,List.length_map,rows_length,
    caps,List.length_finRange]
end PublicGoods.Exact.Bits
