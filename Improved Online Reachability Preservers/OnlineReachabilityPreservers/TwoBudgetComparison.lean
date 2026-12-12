import OnlineReachabilityPreservers.HalfFullLatticeComparison
import OnlineReachabilityPreservers.PowerProjection
import OnlineReachabilityPreservers.ExtremalCopyBounds

/-! An explicit two-budget bound for the printed half benchmark of Lemma 39. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset Filter Topology
local notation "Before" => SourceAudit.BeforeIn

/-- Uniformly in both budgets, without a variable exponent slack. -/
noncomputable def halfFullLoss (n p : ℝ) : ℝ :=
  min (n^(3483/25000:ℝ)) (p^(5/37:ℝ))

private theorem chosen_exponents :
    ∃ j : ℕ, 27/37 ≤ onlineFirstExponent j ∧ onlineFirstExponent j ≤ 1 ∧
      14017/20000 ≤ onlineSecondExponent j ∧ onlineSecondExponent j ≤ 1 := by
  have lo : 0 < onlineCubic (14017/20000) := by norm_num [onlineCubic]
  have hi : onlineCubic (701/1000) < 0 := by norm_num [onlineCubic]
  obtain ⟨a,ha,hz⟩ := intermediate_value_Icc' (by norm_num : (14017:ℝ)/20000 ≤ 701/1000)
    (show Continuous onlineCubic by unfold onlineCubic; fun_prop).continuousOn
    (show 0 ∈ Set.Icc (onlineCubic (701/1000)) (onlineCubic (14017/20000)) from ⟨hi.le,lo.le⟩)
  have ht : 14017/20000 < a := ha.1.lt_of_ne fun e => lo.ne' (e ▸ hz)
  have hu : a < 701/1000 := ha.2.lt_of_ne fun e => hi.ne (e ▸ hz)
  have hf : 27/37 < (2+a)/(3+a) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  obtain ⟨_,bs,as',bl,al⟩ := theorem38_exponent_limits (α := a) ⟨by linarith,hu⟩ hz
  obtain ⟨j,hj,hj'⟩ := ((al.eventually (Ioi_mem_nhds hf)).and (bl.eventually (Ioi_mem_nhds ht))).exists
  exact ⟨j,le_of_lt hj,(as' j).2.le.trans (by norm_num),le_of_lt hj',(bs j).2.le.trans (by linarith)⟩

private theorem log_envelope {x y z a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a₀ : 27/37 ≤ a) (a₁ : a ≤ 1) (b₀ : 14017/20000 ≤ b) (b₁ : b ≤ 1)
    (vx : x ≤ z) (vy : y ≤ z)
    (one : 2/3*x+1/2*y ≤ z) (two : 1/2*x+2/3*y ≤ z) (three : 2/5*x+3/4*y ≤ z) :
    a*x+(2-2*a)*y ≤ min (3483/25000*x) (5/37*y)+z ∧
    (2-2*b)*x+b*y ≤ min (3483/25000*x) (5/37*y)+z := by
  rw [← min_add_add_right]
  constructor
  · by_cases split : x ≤ 2*y
    · have h := mul_nonneg (sub_nonneg.mpr a₀) (sub_nonneg.mpr split)
      apply le_min <;> linarith
    · have h := mul_nonneg (sub_nonneg.mpr a₁) (sub_nonneg.mpr (le_of_not_ge split))
      apply le_min <;> linarith
  · by_cases split : y ≤ 2*x
    · have h := mul_nonneg (sub_nonneg.mpr b₀) (sub_nonneg.mpr split)
      apply le_min <;> linarith
    · have h := mul_nonneg (sub_nonneg.mpr b₁) (sub_nonneg.mpr (le_of_not_ge split))
      apply le_min <;> linarith

private theorem loss_one {n p : ℝ} (hn : 1 ≤ n) (hp : 1 ≤ p) : 1 ≤ halfFullLoss n p :=
  le_min (Real.one_le_rpow hn (by norm_num)) (Real.one_le_rpow hp (by norm_num))

private theorem envelope_rate {n p z a b : ℝ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (a₀ : 27/37 ≤ a) (a₁ : a ≤ 1) (b₀ : 14017/20000 ≤ b) (b₁ : b ≤ 1)
    (vx : n ≤ z) (vy : p ≤ z)
    (rates : max (n^(2/3:ℝ)*p^(1/2:ℝ))
      (max (n^(1/2:ℝ)*p^(2/3:ℝ)) (n^(2/5:ℝ)*p^(3/4:ℝ))) ≤ z) :
    onlineRate a b n p ≤ halfFullLoss n p * z := by
  have np := zero_lt_one.trans_le hn
  have pp := zero_lt_one.trans_le hp
  have zp := np.trans_le vx
  have lp := zero_lt_one.trans_le (loss_one hn hp)
  have logRate {u v : ℝ} (h : n^u*p^v ≤ z) : u*Real.log n+v*Real.log p ≤ Real.log z := by
    have f := Real.log_le_log (by positivity) h
    rwa [Real.log_mul (by positivity) (by positivity),Real.log_rpow np,Real.log_rpow pp] at f
  obtain ⟨one,two,three⟩ : n^(2/3:ℝ)*p^(1/2:ℝ) ≤ z ∧ n^(1/2:ℝ)*p^(2/3:ℝ) ≤ z ∧
      n^(2/5:ℝ)*p^(3/4:ℝ) ≤ z := by simpa only [max_le_iff] using rates
  have bounds := log_envelope (Real.log_nonneg hn) (Real.log_nonneg hp) a₀ a₁ b₀ b₁
    (Real.log_le_log np vx) (Real.log_le_log pp vy) (logRate one) (logRate two) (logRate three)
  have convert {u v : ℝ} (h : u*Real.log n+v*Real.log p ≤
      min (3483/25000*Real.log n) (5/37*Real.log p)+Real.log z) :
      n^u*p^v ≤ halfFullLoss n p*z := by
    apply (Real.log_le_log_iff (by positivity) (mul_pos lp zp)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow np,Real.log_rpow pp,
      Real.log_mul lp.ne' zp.ne']
    refine h.trans (add_le_add_left ?_ _)
    unfold halfFullLoss
    rw [← Real.log_rpow np,← Real.log_rpow pp]
    rcases le_total (n^(3483/25000:ℝ)) (p^(5/37:ℝ)) with l|r
    · rw [min_eq_left l]; exact min_le_left _ _
    · rw [min_eq_right r]; exact min_le_right _ _
  have le := le_mul_of_one_le_left zp.le (loss_one hn hp)
  exact max_le (vx.trans le) (max_le (convert bounds.1) (max_le (convert bounds.2) (vy.trans le)))

/-- One constant compares every indexed half-free family from cutoff
four on with any indexed all-size full maximum at the exact budgets. -/
theorem indexed_half_to_full_two_budget :
    ∃ C ≥ (1:ℝ), ∀ {n p k : ℕ}, 0 < n → 0 < p → 4 ≤ k →
      ∀ full : Fin p → List (Fin n),
        (∀ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) →
          BridgeFree (Before rows) p → (∑ i, (rows i).length) ≤ ∑ i, (full i).length) →
        n ≤ (∑ i, (full i).length) → p ≤ (∑ i, (full i).length) →
      ∀ half : Fin p → List (Fin n), (∀ i, (half i).Nodup) → HalfBridgeFree (Before half) k →
        (∑ i, ((half i).length:ℝ)) ≤ C*halfFullLoss n p*((∑ i, (full i).length : ℕ):ℝ) := by
  obtain ⟨j,al,au,bl,bu⟩ := chosen_exponents
  obtain ⟨K,hK,online⟩ := theorem38_list_iteration.{0} j
  refine ⟨7077888*K,by linarith,?_⟩
  intro n p k hn hp four full top dense long half simple free
  let M := ∑ i, (full i).length
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have vn : (n:ℝ) ≤ (M:ℝ) := by exact_mod_cast dense
  have rp : (p:ℝ) ≤ (M:ℝ) := by exact_mod_cast long
  have m0 : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
  by_cases h : 2 ≤ n ∧ p ≤ n^2
  · have compare := envelope_rate n1 p1 al au bl bu (by linarith : (n:ℝ) ≤ 7077888*(M:ℝ))
      (by linarith) (three_lattice_rates_le_full h.1 hp h.2 full top)
    have first := online (Fin n) p half simple (fun d hd => free (hd.trans four))
    rw [Fintype.card_fin] at first
    exact first.trans ((mul_le_mul_of_nonneg_left compare (zero_le_one.trans hK)).trans_eq
      (by unfold M; ring))
  · have many : 2*(n*n-n) ≤ (3:ℕ)*(3-1)*p := by
      by_cases small : n < 2
      · have one : n = 1 := by omega
        simp [one]
      · have big : n^2 < p := Nat.lt_of_not_ge (fun le => h ⟨by omega,le⟩)
        rw [pow_two] at big
        omega
    have bounded := halfBridgeFree_mass_le_of_unbalanced_budgets half simple free
      (by omega) hn hp (by decide : 3 ≤ 3) (Or.inl many)
    have small : (∑ i, ((half i).length:ℝ)) ≤ 3*(M:ℝ) := by
      exact_mod_cast bounded.trans (Nat.mul_le_mul_left _ (max_le dense long))
    apply small.trans
    apply mul_le_mul_of_nonneg_right _ m0
    exact (show 3 ≤ 7077888*K by linarith).trans
      (le_mul_of_one_le_right (by linarith) (loss_one n1 p1))

/-- An exact mass cap can always be imposed before full cleaning. -/
theorem full_subfamily_exact_mass {n p L : ℕ}
    (full : Fin p → List (Fin n)) (ss : ∀ i, (full i).Nodup)
    (free : BridgeFree (Before full) p) (fit : L ≤ ∑ i, (full i).length) :
    ∃ out : Fin p → List (Fin n), (∀ i, (out i).Nodup) ∧
      (∀ d, IsEmpty (Bridge (Before out) d)) ∧ (∑ i, (out i).length) = L := by
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq
    (fit.trans_eq (pieceIncidences_card ss univ).symm)
  obtain ⟨rows,simple,ok,mass⟩ := power_restrict_incidences (half := false)
    (k := p) full ss free T sub
  obtain ⟨out,good,allowed,total⟩ := exists_disjoint_copies_with_budgets (t := 1)
    rows simple ok (by simpa using card_le_univ (T.image Prod.snd) : 1*(T.image Prod.snd).card ≤ n)
      (by simpa using card_le_univ (T.image Prod.fst) : 1*(T.image Prod.fst).card ≤ p)
  rw [one_mul,mass,card] at total
  exact ⟨out,good,bridgeFree_all_of_cutoff_ge_min allowed (min_le_right n p),total⟩

/-- For any dense simple half input at cutoff at least four with
p ≤ n², the distinct full output excludes every bridge size and has
mass between the input divided by the stated loss and the input.
Its four bounds are computed at the output averages. -/
theorem half_to_full_two_budget :
    ∃ C ≥ (1:ℝ), ∀ {n p k : ℕ}, 0 < n → 0 < p → 4 ≤ k → p ≤ n^2 →
      ∀ half : Fin p → List (Fin n), (∀ i, (half i).Nodup) → HalfBridgeFree (Before half) k →
      n ≤ (∑ i, (half i).length) → p ≤ (∑ i, (half i).length) →
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
        (∀ d, IsEmpty (Bridge (Before clean) d)) ∧ listOutputAverageCaps clean ∧
        (∑ i, (clean i).length) ≤ (∑ i, (half i).length) ∧
        ((∑ i, (half i).length : ℕ):ℝ) ≤ C*halfFullLoss n p*((∑ i, (clean i).length : ℕ):ℝ) := by
  obtain ⟨K,hK,compare⟩ := indexed_half_to_full_two_budget
  refine ⟨K*9414,by linarith,?_⟩
  intro n p k hn hp four cap half ss hf dense long
  obtain ⟨full,simple,free,top,vd,rd⟩ := localOrderExtremal_isDense n p p false hn hp
  let H := ∑ i, (half i).length
  let M := min H (∑ i, (full i).length)
  have one := loss_one (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (by exact_mod_cast hp : 1 ≤ (p:ℝ))
  have upper : (H:ℝ) ≤ K*halfFullLoss n p*(M:ℝ) := by
    unfold M
    rw [Nat.cast_min, mul_min_of_nonneg _ _ (mul_nonneg (zero_le_one.trans hK) (zero_le_one.trans one))]
    refine le_min (le_mul_of_one_le_left (Nat.cast_nonneg H) (one_le_mul_of_one_le_of_one_le hK one)) ?_
    simpa only [H,Nat.cast_sum] using compare hn hp four full top vd rd half ss hf
  obtain ⟨part,sp,all,total⟩ := full_subfamily_exact_mass (L := M) full simple free (min_le_right ..)
  have vn : n ≤ M := le_min dense vd
  have rp : p ≤ M := le_min long rd
  let cut := max 2 p
  obtain ⟨v,hv,q,hq,clean,inj,ne,nd,ok,retain,under,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := false) (k := cut)
      (retention := 523) (le_max_left _ _) hn hp vn rp cap (by
        obtain ⟨a,ha,b,hb,out,so,fo,keep,low,c⟩ := regularization_list_output_average_full_all
          part sp all hn hp (vn.trans_eq total.symm) (rp.trans_eq total.symm)
        exact ⟨a,ha,b,hb,out,so,fun d _ => fo d,total.symm.trans_le keep,low.trans_eq total,c⟩)
  refine ⟨v,hv,q,hq,clean,inj,fun i => ⟨ne i,nd i⟩,
    bridgeFree_all_of_cutoff_ge_min ok ((min_le_right _ _).trans (hq.trans (le_max_right _ _))),
    caps,under.trans (min_le_left ..),upper.trans ?_⟩
  have bound : (M:ℝ) ≤ 9414*((∑ i, (clean i).length : ℕ):ℝ) := by exact_mod_cast retain
  exact (mul_le_mul_of_nonneg_left bound
    (mul_nonneg (zero_le_one.trans hK) (zero_le_one.trans one))).trans_eq (by ring)

/-- The printed half maximum is the benchmark, including when p > n.
Only feasibility at the exact half budgets is assumed. -/
theorem literal_half_maximum_two_budget :
    ∃ C ≥ (1:ℝ), ∀ {n p k : ℕ}, 0 < n → 0 < p → 4 ≤ k →
      (∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
        (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) k) →
      ∃ half : Fin p → List (Fin n), Function.Injective half ∧
        (∀ i, half i ≠ [] ∧ (half i).Nodup) ∧ HalfBridgeFree (Before half) k ∧
        (∀ other : Fin p → List (Fin n), Function.Injective other →
          (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) k →
          (∑ i, (other i).length) ≤ ∑ i, (half i).length) ∧
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
          (∀ d, IsEmpty (Bridge (Before clean) d)) ∧ listOutputAverageCaps clean ∧
          (∑ i, (clean i).length) ≤ (∑ i, (half i).length) ∧
          ((∑ i, (half i).length : ℕ):ℝ) ≤ C*halfFullLoss n p*((∑ i, (clean i).length : ℕ):ℝ) := by
  obtain ⟨C,hC,result⟩ := half_to_full_two_budget
  refine ⟨C,hC,?_⟩
  intro n p k hn hp four feasible
  obtain ⟨half,dist,rows,legal,top,dense,long⟩ :=
    localOrderDistinctExtremal_isDense (k := k) true hp feasible
  have cap := distinctPathCount_le_square half dist (fun i => (rows i).1) (fun i => (rows i).2)
    (by omega : 2 ≤ k) legal
  exact ⟨half,dist,rows,legal,top,
    result hn hp four cap half (fun i => (rows i).2) legal dense long⟩

end OnlineReachabilityPreservers
