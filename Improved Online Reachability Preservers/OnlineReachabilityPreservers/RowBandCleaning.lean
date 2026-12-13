import OnlineReachabilityPreservers.RowBandDegree

/-! One upper length bound suffices for output-average cleaning through eight. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RowBand
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k M B C : ℕ}

def Clean (n p k M C : ℕ) : Prop :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ rows : Fin q → List (Fin v),
    (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) k ∧
    M ≤ C * (∑ i, (rows i).length) ∧ (∑ i, (rows i).length) ≤ M ∧ listOutputAverageCaps rows

def Short (n p k M C B : ℕ) : Prop :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ rows : Fin q → List (Fin v),
    (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) k ∧
    M ≤ C * (∑ i, (rows i).length) ∧ (∑ i, (rows i).length) ≤ M ∧
    ∀ i, q * (rows i).length ≤ B * ∑ j, (rows j).length

def loss (k B : ℕ) := cost k * (25600*(1024*(Nat.log 2 (limit k B)+1)))

theorem loss_pos (k B : ℕ) : 0 < loss k B := by
  have := cost_pos k
  unfold loss
  positivity

theorem Clean.short (h : Clean n p k M C) : Short n p k M C 4 := by
  obtain ⟨v,hv,q,hq,rows,simple,free,lower,upper,caps⟩ := h
  refine ⟨v,hv,q,hq,rows,simple,free,lower,upper,fun i => ?_⟩
  have pos : 0 < q := Nat.zero_lt_of_lt i.isLt
  have cap := (caps.2 i).2
  rw [Fintype.card_fin,← mul_div_assoc] at cap
  rw [mul_comm q]
  exact_mod_cast (le_div_iff₀ (by positivity : 0 < (q : ℝ))).mp cap

theorem clean {rows : Fin p → List (Fin n)}
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (positive : 0 < ∑ i, (rows i).length) (lo : 6 ≤ k) (hi : k ≤ 8)
    (small : ∀ i, p * (rows i).length ≤ B * ∑ j, (rows j).length) :
    Clean n p k (∑ i, (rows i).length) (loss k B) := by
  let M := ∑ i, (rows i).length
  change 0 < M at positive
  have present : (pieceIncidences rows univ).Nonempty :=
    card_pos.mp ((pieceIncidences_card ss univ).symm ▸ positive)
  obtain ⟨⟨i,z⟩,_⟩ := present
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  by_cases dense : n ≤ M
  · obtain ⟨v,hv,out,nd,ok,keep,upper,fr,fg⟩ := bands ss free hn dense lo hi small
    let S := pieceIncidences out univ
    have count : S.card = ∑ j, (out j).length := pieceIncidences_card nd univ
    have pos := Nat.pos_of_mul_pos_left (positive.trans_le keep)
    have hit : S.Nonempty := card_pos.mp (count.symm ▸ pos)
    obtain ⟨T,sub,active,rr,rg,dr,dg⟩ :=
      exists_band_density_block Prod.fst Prod.snd hit fr fg
    let F := 1024*(Nat.log 2 (limit k B)+1)
    have transfer {a : ℕ} {f : Fin p × Fin v → Fin a} (d : BandDensity (limit k B) S T f) :
        (∑ i, (out i).length) * (T.image f).card ≤ F*T.card*a := by
      rw [← count]
      exact d.trans (Nat.mul_le_mul_left _ (by simpa using card_le_univ (S.image f)))
    obtain ⟨w,hw,q,hq,clean,simple,legal,lower,cap,caps⟩ :=
      regularization_list_output_average_of_density_block (k := k) true out nd ok pos T sub
        active rr rg (by unfold F; positivity : 0 < F) (transfer dr) (transfer dg)
    refine ⟨w,hw.trans hv,q,hq,clean,simple,legal,?_,cap.trans upper,caps⟩
    rw [loss,mul_assoc]
    exact keep.trans (Nat.mul_le_mul_left _ lower)
  have bound : M ≤ loss k B * max (min n M) (min p M) :=
    (show M ≤ max (min n M) (min p M) by omega).trans (Nat.le_mul_of_pos_left _ (loss_pos _ _))
  obtain ⟨v,hv,q,hq,out,nd,ok,mass,cap,caps⟩ :=
    regularization_list_output_average_of_linear_mass_with_factor (k := k) true
      (lt_min hn positive) (lt_min hp positive) (min_le_right n M) (min_le_right p M) bound
  exact ⟨v,hv.trans (min_le_left _ _),q,hq.trans (min_le_left _ _),out,nd,ok,mass,cap,caps⟩

theorem Short.clean (h : Short n p k M C B) (positive : 0 < M) (lo : 6 ≤ k) (hi : k ≤ 8) :
    Clean n p k M (C * loss k B) := by
  obtain ⟨v,hv,q,hq,rows,nd,ok,low,up,small⟩ := h
  obtain ⟨a,ha,b,hb,out,ss,free,lower,upper,caps⟩ := RowBand.clean nd ok
    (Nat.pos_of_mul_pos_left (positive.trans_le low)) lo hi small
  refine ⟨a,ha.trans hv,b,hb.trans hq,out,ss,free,?_,upper.trans up,caps⟩
  rw [mul_assoc]
  exact low.trans (Nat.mul_le_mul_left _ lower)

end OnlineReachabilityPreservers.RowBand
