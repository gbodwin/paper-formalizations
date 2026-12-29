import Accounting20
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Calibrated
open Oracle Learn GraphRegularity.Dynamic
variable {V : Type} [Fintype V] [Nonempty V]

def accepts (A : Mat V) (τ : ℝ) (find : Mat V → Cut V) (r : ℕ) :=
  pass A τ find r (trial A τ find r (pickTrial A τ find r))

def schedule (A : Mat V) (τ : ℝ) (find : Mat V → Cut V) : Finset ℕ :=
  (Icc 1 (Fintype.card V)).filter (accepts A τ find)

def stop (A : Mat V) (τ : ℝ) (find : Mat V → Cut V) :=
  let L := schedule A τ find
  if h : L.Nonempty then L.min' h else Fintype.card V + 1

omit [Nonempty V] in
theorem choice (A : Mat V) (τ : ℝ) (find : Mat V → Cut V) :
    let r := stop A τ find
    (0 < r ∧ r ≤ Fintype.card V ∧ accepts A τ find r) ∨ r = Fintype.card V+1 := by
  unfold stop
  dsimp only
  split
  next h =>
    obtain ⟨t,u⟩ := mem_filter.mp ((schedule A τ find).min'_mem h)
    exact .inl ⟨(mem_Icc.mp t).1,(mem_Icc.mp t).2,u⟩
  next => exact .inr rfl

omit [Nonempty V] in
theorem stop_le (A : Mat V) (τ : ℝ) (find : Mat V → Cut V)
    {r : ℕ} (hr : 0 < r) (h : accepts A τ find r) : stop A τ find ≤ r := by
  by_cases hn : r ≤ Fintype.card V
  · have u : r ∈ schedule A τ find := mem_filter.mpr ⟨mem_Icc.mpr ⟨hr,hn⟩,h⟩
    have s : (schedule A τ find).Nonempty := ⟨r,u⟩
    simp only [stop,dite_eq_left s]
    exact min'_le _ _ u
  · rcases choice A τ find with e|e <;> omega

def algorithm (A : Mat V) (K ε : ℝ) (find : Mat V → Cut V)
    (ok : ℕ → Prop) (b : Bool) :=
  let τ := slack K ε (m A)
  let r := stop A τ find
  if r ≤ Fintype.card V then
    Dynamic.solve A (learned A τ find r) τ find (tree V) r ok b
  else bestSide A univ ok b

theorem accepted (A : Mat V) (find : Mat V → Cut V) {K τ : ℝ}
    (ha : ∀ p, 0 ≤ A p) (hm : 0 < m A)
    (hk : 0 ≤ K) (oracle : Guarantee find K) {r : ℕ}
    (hs : accepts A τ find r) :
    let D := learned A τ find r
    (∀ i, 0 < D i) ∧ mass D = 3 ∧
    ∀ C, |rect (A - full D (decode D (walk A D τ find r))) C| ≤ K * (2*τ) := by
  intro D
  have hi : 0 < total A := by unfold m at hm; linarith only [hm]
  have p : (∀ i, 0 < D i) ∧ mass D = 3 :=
    diag_prop (mu_prob ha hi) (play_prob (run_nn _ _))
  refine ⟨p.1,p.2,fun C => ?_⟩
  rw [← restore p.1]
  exact (oracle _ C).trans (mul_le_mul_of_nonneg_left hs hk)

theorem works (A : Mat V) (find : Mat V → Cut V) {K ε : ℝ}
    (ha : ∀ p, 0 ≤ A p) (hm : 0 < m A) (he : 0 < ε)
    (hk : 0 ≤ K) (oracle : Guarantee find K)
    (ok : ℕ → Prop) (b : Bool) (S : Finset V) (hS : ok S.card) :
    let T := algorithm A K ε find ok b
    ok T.card ∧ signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) + ε*m A := by
  let τ := slack K ε (m A)
  let r := stop A τ find
  have ht : 0 < τ := by unfold τ slack; positivity
  unfold algorithm
  dsimp only
  split
  next h =>
    have hp : accepts A τ find r := by
      rcases choice A τ find with z|z
      · exact z.2.2
      · change r ≤ Fintype.card V at h
        change r = _ at z
        omega
    let D := learned A τ find r
    obtain ⟨hd,_,close⟩ := accepted A find ha hm hk oracle hp
    let C := fun i : Fin r => chosen A D τ find i.val
    let c := fun i : Fin r => coeff A D τ find i.val
    have bound (i : Fin r) : |c i| * (part D C univ (i,true) * part D C univ (i,false)) ≤ τ := by
      apply le_trans _ (term_bound A D τ find (positive_mass hd) ht i.val)
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [sq]
      exact mul_le_mul (part_bound hd C univ _).2 (part_bound hd C univ _).2
        (part_bound hd C univ _).1 (positive_mass hd).le
    have prec : 2 * r * (height (tree V) : ℝ) * τ ≤ resolution r (height (tree V)) * τ := by
      unfold resolution
      push_cast
      linarith only [ht]
    have tree_ok := (balanced (V := V)).choose_spec
    have ans := optimize A hd (tree V) tree_ok.2.1 tree_ok.1 C c _ (short A D τ find hd r)
      (by unfold resolution; omega) prec bound close ok b S hS
    rw [show 2 * (K * (2 * τ)) + τ = ε*m A by unfold τ slack; field_simp; ring] at ans
    exact ans
  next =>
    let U := (univ : Finset (Finset V)).filter (fun X => ok X.card)
    have h : S ∈ U := mem_filter.mpr ⟨mem_univ _,hS⟩
    have hn : U.Nonempty := ⟨S,h⟩
    have hb := (U.exists_max_image (fun X => signed b (Dynamic.score A X)) hn).choose_spec
    unfold bestSide
    dsimp only
    rw [dite_eq_left hn]
    exact ⟨(mem_filter.mp hb.1).2,(hb.2 _ h).trans (le_add_of_nonneg_right (by positivity))⟩

end GraphRegularity.Calibrated
