import WeightedAdditive.RandomResults
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

/-- Loop-free unit clique, represented without a choice of edge orientation. -/
def clique (V : Type) [Fintype V] : Graph V where
  E := univ.biUnion fun x : V => (univ.erase x).image fun y => s(x,y)
  w := fun _ => 1
  W := 1
  nonneg := zero_le_one
  pos := fun _ _ => zero_lt_one
  bound := fun _ _ => le_rfl

variable [Fintype V]

theorem in_clique (h : x ≠ y) : s(x,y) ∈ (clique V).E :=
  mem_biUnion.mpr ⟨x,mem_univ _,mem_image_of_mem _ (mem_erase.mpr ⟨h.symm,mem_univ _⟩)⟩

theorem exact_edge (h : x ≠ y) (can : Can (clique V) H x y (dist (clique V) x y)) :
    s(x,y) ∈ H := by
  have e := in_clique h
  have upper : dist (clique V) x y ≤ 1 := (Can.edge e e).lower
  obtain ⟨_,le,D,_,q⟩ := can
  have sub : D ⊆ H := sdiff_eq_empty_iff_subset.mp
    (card_eq_zero.mp (Nat.eq_zero_of_le_zero q.cost))
  generalize eq : 0 = i at q
  cases q with
  | nil => exact (h rfl).elim
  | step _ t =>
    have first := (insert_subset_iff.mp sub).1
    cases t with
    | nil => exact first
    | step _ w =>
      simp only [clique] at le upper
      linarith [w.nn]

def HasTrees (G : Graph V) (O : Finset V → Ed V) :=
  ∀ R, ∀ r ∈ R, ∀ x, Reach G x r → Can G (O R) x r (dist G x r)

theorem trees_exist (G : Graph V) : ∃ O, HasTrees G O := by
  choose O _ _ ok using trees G
  exact ⟨O,ok⟩

abbrev Half (m : ℕ) := Bool × Fin m

variable {m : ℕ}

def leftRoots (R : Finset (Half m)) := univ.filter fun i => (false,i) ∈ R

theorem forcedStars {O : Finset (Half m) → Ed (Half m)} (h : HasTrees (clique _) O)
    (R : Finset (Half m)) : #(leftRoots R)*m ≤ #(O R) := by
  let f := fun p : Fin m × Fin m => s((true,p.2),(false,p.1))
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    simp [f] at e
    exact Prod.ext e.2 e.1
  have sub : ((leftRoots R) ×ˢ (univ : Finset (Fin m))).image f ⊆ O R := by
    intro e he
    obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp he
    have hr := (mem_filter.mp (mem_product.mp hp).1).2
    have ne : (true,j) ≠ (false,i) := by simp
    have edge := in_clique ne
    exact exact_edge ne (h R (false,i) hr (true,j) ⟨_,Can.edge edge edge⟩)
  have ct := card_le_card sub
  rwa [card_image_of_injective _ inj,card_product,card_univ,Fintype.card_fin] at ct

theorem expectedForced {O : Finset (Half m) → Ed (Half m)}
    (h : HasTrees (clique _) O) (r : Rate) :
    (m:ℝ)*r.p*m ≤ (bern (Half m) r).avg (fun R => (#(O R):ℝ)) := by
  let μ := bern (Half m) r
  have count : μ.avg (fun R => (#(leftRoots R):ℝ)) = m*r.p := by
    have eq : ∀ R : Finset (Half m), (#(leftRoots R):ℝ) =
        ∑ i : Fin m, ind ((false,i) ∈ R) := fun _ => ind_card _ _
    rw [funext eq,μ.summation univ (fun i R => ind ((false,i) ∈ R))]
    change (∑ i : Fin m, (bern (Half m) r).prob (fun R => (false,i) ∈ R)) = _
    simp [single_prob]
  rw [← count,← μ.scale]
  exact μ.mono (fun R => by exact_mod_cast forcedStars h R)

/-- For n=q^5 and d=q^2 with q even, the printed q^4/n sampling rate
already forces expected size at least q^9/4, counting only cross-half edges. -/
theorem printedRate {q : ℕ} (hq : 0 < q) (hm : 2*m = q^5)
    {O : Finset (Half m) → Ed (Half m)} (h : HasTrees (clique _) O) :
    (q:ℝ)^9 ≤ 4 * (bern (Half m) (rate ((q^2)^2) (q^5))).avg (fun R => (#(O R):ℝ)) := by
  let r := rate ((q^2)^2) (q^5)
  have rate_eq : r.p * (q:ℝ)^5 = (q:ℝ)^4 := by
    have p : 0 < (q:ℝ)^5 := by positivity
    have small : (q:ℝ)^4 ≤ (q:ℝ)^5 := by
      exact_mod_cast (Nat.pow_le_pow_right hq (by decide : 4 ≤ 5))
    simp only [r,rate,Nat.cast_pow,← pow_mul]
    rw [min_eq_left ((div_le_iff₀ p).mpr (by simpa using small)),div_mul_cancel₀ _ p.ne']
  have a : 2*(m:ℝ) = (q:ℝ)^5 := by exact_mod_cast hm
  apply le_trans _ (mul_le_mul_of_nonneg_left (expectedForced h r) (by norm_num : (0:ℝ) ≤ 4))
  apply le_of_eq
  calc
    _ = (q:ℝ)^4 * (q:ℝ)^5 := by ring
    _ = _ := by rw [← rate_eq,← a]; ring


theorem cliqueObstruction (C cutoff : ℕ) :
    ∃ q m : ℕ, cutoff < q ∧ 0 < q ∧ Fintype.card (Half m) = q^5 ∧
    (∃ O, HasTrees (clique (Half m)) O) ∧
    ∀ O, HasTrees (clique (Half m)) O →
      (C:ℝ)*(q:ℝ)^7 < (bern (Half m) (rate ((q^2)^2) (q^5))).avg (fun R => (#(O R):ℝ)) := by
  let t := 2*C+cutoff+1
  let q := 2*t
  let m := t*q^4
  have hq : 0 < q := by unfold q t; omega
  have hm : 2*m = q^5 := by unfold m; rw [← mul_assoc]; exact (pow_succ' q 4).symm
  refine ⟨q,m,by unfold q t; omega,hq,by simpa [Half] using hm,trees_exist _,?_⟩
  intro O h
  have hl : 4*C < q^2 := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) q
    unfold q t at *
    omega
  have hl' : 4*(C:ℝ) < (q:ℝ)^2 := by exact_mod_cast hl
  have bad := mul_lt_mul_of_pos_right hl' (by positivity : 0 < (q:ℝ)^7)
  linarith [printedRate hq hm h]

end WA
