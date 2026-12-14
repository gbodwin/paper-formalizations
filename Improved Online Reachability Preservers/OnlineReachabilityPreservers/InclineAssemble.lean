import OnlineReachabilityPreservers.InclineCharge
import OnlineReachabilityPreservers.HalfSixCapacityTrim

/-! Assemble row-dependent choices in parent order, with the total slot
cost bounded by three times the original mass. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Incline
open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p M L h : ℕ} {u : Fin p → List (Fin n)}

def Result (n p M c : ℕ) : Prop :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
    (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
    M ≤ c*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean

theorem assemble (nd : ∀ i, (u i).Nodup) (free : HalfBridgeFree (Before u) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ u i → x ∈ u j → y ∈ u i → y ∈ u j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture u P z B) (ph : 0 < h)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (upper : (∑ i, (u i).length) ≤ M)
    (many : M ≤ 20*∑ i, (mixed u i (M/p)).card) (small : ¬ Large u (M/p) h M) :
    Result n p M (768000*(factor h*(4*(3*factor h)))) := by
  let L := M/p
  have pos : 0 < L := Nat.div_pos long hp
  obtain ⟨parts,pack,keep⟩ := charge nd free unique safe pos ph (Nat.mul_div_le M p) upper many small
  let J := Σₗ i : Fin p, Slots u i L
  let parent (j : J) := j.fst
  let cut (j : J) := parts j.fst j.snd
  have below (j : J) : (cut j).Sublist (u (parent j)) := (pack j.fst).1 _
  have mono : Monotone parent := by
    rintro ⟨i,a⟩ ⟨j,b⟩ le
    rcases Sigma.Lex.le_def.mp le with h | ⟨h,_⟩
    · exact h.le
    exact h.le
  have transfer {lo hi : Fin p → Fin n → Fin n → ℕ}
      (test : ∀ i, Clear u (parts i) (fun _ => i) lo hi) : Clear u cut parent lo hi := by
    rintro ⟨i,a⟩ ⟨j,b⟩ x y z w ne same
    change i = j at same
    subst j
    exact @test i a b x y z w (fun eq => ne (by subst b; rfl)) rfl
  have legal : HalfBridgeFree (Before cut) 6 := by
    refine oriented parent mono
      (fun {j _ _} e => listBefore_of_sublist (paths := fun j => u (parent j))
        (cut := cut) (nd _) (below j) e) ?_ free (fun {_ _ _ _} ne => unique ne)
      safe (transfer fun i => (pack i).2.2.2.1) (transfer fun i => (pack i).2.2.2.2)
    rintro ⟨i,a⟩ ⟨j,b⟩ x ne same
    change i = j at same
    subst j
    exact (pack i).2.1 (j := a) (k := b) (x := x) (fun eq => ne (by subst b; rfl))
  have total : (∑ j, (cut j).length) = ∑ i, ∑ j, (parts i j).length := by
    rw [Fintype.sum_equiv (ofLex : J ≃ (Σ i : Fin p, Slots u i L))
      (fun j => (cut j).length) (fun j => (parts j.fst j.snd).length) (fun _ => rfl),
      Fintype.sum_sigma]
  rw [← total] at keep
  refine halfSix_capacity_trim cut (fun j => (below j).nodup (nd _)) legal
    hn hp dense long (show M/p ≤ L from le_rfl) (by unfold factor; positivity : 0 < 3*factor h)
    ?_ (fun j => (pack j.fst).2.2.1 _) keep ?_
  · rw [mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left 3 keep)
    simp only [J,Slots,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin,sum_mul,
      Nat.add_mul,one_mul,mul_assoc,sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul]
    have le := (sum_le_sum (s := univ) fun i _ => Nat.div_mul_le_self (u i).length L).trans upper
    have : p*L ≤ M := Nat.mul_div_le M p
    omega
  rw [total]
  refine le_trans (sum_le_sum ?_) upper
  intro i _
  let sets (j : Slots u i L) := (parts i j).toFinset
  have sep : (↑(univ : Finset (Slots u i L)) : Set (Slots u i L)).PairwiseDisjoint sets := by
    intro a _ b _ ne
    exact disjoint_left.mpr fun _ ha hb => (pack i).2.1 ne (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
  have within : univ.biUnion sets ⊆ (u i).toFinset := by
    intro x hx
    obtain ⟨j,_,on⟩ := mem_biUnion.mp hx
    exact List.mem_toFinset.mpr (((pack i).1 j).subset (List.mem_toFinset.mp on))
  have size := card_le_card within
  rw [card_biUnion sep,List.toFinset_card_of_nodup (nd i)] at size
  simpa only [sets,List.toFinset_card_of_nodup (((pack i).1 _).nodup (nd i))] using size

end OnlineReachabilityPreservers.Incline
