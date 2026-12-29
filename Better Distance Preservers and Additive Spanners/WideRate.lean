import WideCover
namespace Better.Balls
universe u

/-- Integer middle interval. PrefixBudget is proved for a constructed H and
the padded sweep, with the selected width q and an exclusive classification. -/
theorem wide_initial {a : ℕ} (ha : 0 < a) :
    ∃ K L : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (b e D : ℕ),
      0 < b → 0 < e → 0 < D → (∀ d : ℕ, d^a ≤ Fintype.card V → d ≤ D) →
      8*Fintype.card V ≤ b^7*e^3 → b ≤ e^2 → e ≤ b^2 →
      ∃ (q : ℕ) (H : SimpleGraph V) (I : Initial G H a b D e K (L*D) (b*q) (b^2*e)),
        0 < q ∧ q^3 ≤ e^2 ∧ e^2 ≤ 8*q^3 ∧
        Classified I (fun _ m => b^3*(b*q) ≤ 64*m) ∧ PrefixBudget I := by
  obtain ⟨K,L,hk,inner⟩ := wide_inner.{u} ha
  refine ⟨K,L+1,?_⟩
  intro V inst G b e D hb he hd dil bal mid hi
  obtain ⟨q,hq,width,low⟩ := choose_width he
  obtain ⟨hz,room⟩ := wide_room a b hq low
  obtain ⟨H,I,c⟩ := cover_wide G hz ha dil (inner _ b e q D hb he hq hd dil width low mid hi)
    (fun _ m => b^3*(b*q) ≤ 64*m) (fun _ _ _ h => h)
    (fun _ _ rad _ small => wide_choice hb width hk rad small)
  rw [add_mul,one_mul]
  exact ⟨q,H,I.padded hz,hq,width,low,c,contacts_of_scale I hb he hz bal room⟩

theorem dense_complement {n e b : ℕ} (bal : 8*n ≤ b^7*e^3)
    (high : b^2 ≤ e) : n^2 ≤ 1*e^13 := by
  calc
    _ ≤ (b^7*e^3)^2 := Nat.pow_le_pow_left (by omega) _
    _ = (b^2)^7*e^6 := by ring
    _ ≤ e^7*e^6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left high 7)
    _ = _ := by ring

/-- Join the new interval with the earlier low and high theorems.
The choice of algorithm is made after b and the rounded density are known. -/
theorem combined_integer {j : ℕ} (hj : 0 < j) :
    ∃ C : ℕ, 0 < C ∧ Guarantee.{u} j C (fun _ _ => True) := by
  let a := 14*j
  have ha : 0 < a := by unfold a; omega
  obtain ⟨K₁,L₁,light⟩ := touch_initial.{u} ha
  obtain ⟨K₂,L₂,middle⟩ := wide_initial.{u} ha
  obtain ⟨R,_,dense⟩ := theorem_four_high.{u} hj 1
  let K := K₁+K₂
  let L := L₁+L₂
  let U := (1+(K+2))*4^a
  let T := scaleConstant^j*(1+L^a)
  let C := U+T+R+1
  refine ⟨C,by unfold C; omega,?_⟩
  intro V inst G e he range _
  have hn := (pow_pos he 3).trans_le range
  obtain ⟨b,hb,lo,hi⟩ := choose_scale he range
  obtain ⟨D,hd,dn,dil⟩ := choose_dilation hn ha
  by_cases heavy : b^2 ≤ e
  · obtain ⟨J,d,sub,span,cost,err⟩ := dense G e he range (dense_complement lo heavy)
    have rc : R ≤ C := by unfold C; omega
    exact ⟨J,d,sub,span,cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rc)),
      err.trans (Nat.mul_le_mul_right _ rc)⟩
  have witness : ∃ (k l Q : ℕ) (H : SimpleGraph V)
      (I : Initial G H a b D e k (l*D) Q (b^2*e)), k ≤ K ∧ l ≤ L ∧ PrefixBudget I := by
    rcases le_total (e^2) b with sm|mid
    · obtain ⟨H,I,_,cap⟩ := light G b e D hb he hd dil lo sm
      exact ⟨K₁,L₁,_,H,I,by unfold K; omega,by unfold L; omega,cap⟩
    obtain ⟨q,H,I,_,_,_,_,cap⟩ := middle G b e D hb he hd dil lo mid (by omega)
    exact ⟨K₂,L₂,b*q,H,I,by unfold K; omega,by unfold L; omega,cap⟩
  obtain ⟨k,l,Q,H,I,hk,hl,cap⟩ := witness
  obtain ⟨J,⟨sub,span⟩,cost⟩ := contacts_finite hb he cap.completed
  have factor : (l*D)^a ≤ L^a*Fintype.card V := by
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hl _) dn
  refine ⟨J,_,sub,span,?_,(error_rate hd dn factor hi).trans
    (Nat.mul_le_mul_right _ (show T ≤ C by unfold C; omega))⟩
  have h : 1+(k+2)*e ≤ (1+(K+2))*e := by
    rw [add_mul 1,one_mul]
    exact Nat.add_le_add he (Nat.mul_le_mul_right _ (by omega))
  apply cost.trans
  apply (Nat.mul_le_mul_right _ h).trans
  calc
    _ = U*Fintype.card V*e := by unfold U; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show U ≤ C by unfold C; omega))

/-- Candidate alternative proof of the numerical conclusion of Theorem 12.
The modified classification and pooled charge are additional arguments. -/
theorem combined_real {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (E : ℝ),
      1 ≤ E → E ≤ (Fintype.card V:ℝ)^(1/3:ℝ) →
      ∃ (J : SimpleGraph V) (d : ℕ), J ≤ G ∧
        (∀ x y, J.edist x y ≤ G.edist x y + d) ∧
        (J.edgeSet.ncard:ℝ) ≤ C*Fintype.card V*E ∧
        (d:ℝ) ≤ C*(Fintype.card V:ℝ)^(3/7+ε)/E^(9/7:ℝ) := by
  obtain ⟨j,hj,sl⟩ := epsilon_index pos
  obtain ⟨C,hc,g⟩ := combined_integer.{u} hj
  refine ⟨2^9*C,by positivity,?_⟩
  intro V inst G E he lim
  exact real_transfer.{u} (R := fun _ _ => True) (S := fun _ _ => True)
    hj sl hc g (fun _ _ _ _ => trivial) G E he lim trivial
end Better.Balls
