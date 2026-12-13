import OnlineReachabilityPreservers.ProfileMajor

/-! Either a weakly uniform block suffices at the output averages or
all but a 1/t share of the mass belongs to the two thin parts. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Profile
open Finset
variable {N P k M t : ℕ} {half : Bool}

def loss (t : ℕ) := 25600*(t*(1024*(Nat.log 2 (16*t*t)+1)))

def Clean (half : Bool) (k N P M t : ℕ) : Prop :=
  ∃ v ≤ N, ∃ q ≤ P, ∃ out : Fin q → List (Fin v),
    (∀ i, (out i).Nodup) ∧ localOrderAdmissible half k out ∧
    M ≤ loss t*(∑ i, (out i).length) ∧
    (∑ i, (out i).length) ≤ M ∧ listOutputAverageCaps out

theorem alternative (paths : Fin P → List (Fin N))
    (simple : ∀ i, (paths i).Nodup) (ok : localOrderAdmissible half k paths)
    (pos : 0 < ∑ i, (paths i).length) (pt : 0 < t) :
    let M := ∑ i, (paths i).length
    Clean half k N P M t ∨ Nonempty (Parts paths t M) := by
  intro M
  let S := pieceIncidences paths univ
  have eq : S.card = M := pieceIncidences_card simple univ
  change 0 < M at pos
  have ps : 0 < S.card := eq.symm ▸ pos
  obtain ⟨R,rs,rc,rt⟩ := Joint.tail S Prod.fst t ps
  obtain ⟨V,vs,vc,vt⟩ := Joint.tail S Prod.snd t ps
  let T := S \ (R ∪ V)
  have sub : T ⊆ S := sdiff_subset
  by_cases small : t*T.card ≤ M
  · right
    have dis : Disjoint R (V \ R) := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a)
    refine ⟨⟨R,V \ R,dis,rs,sdiff_subset.trans vs,?_,?_,T.card,small,?_⟩⟩
    · exact rc.trans (by simpa using card_le_univ (S.image Prod.fst))
    · have le : ((V \ R).image Prod.snd).card ≤ (V.image Prod.snd).card :=
        card_le_card (image_mono _ sdiff_subset)
      exact (Nat.mul_le_mul_left t le).trans (vc.trans (by simpa using card_le_univ (S.image Prod.snd)))
    · rw [← card_union_of_disjoint dis,show R ∪ (V \ R) = R ∪ V by ext; simp,add_comm]
      exact (card_sdiff_add_card_eq_card (union_subset rs vs)).trans eq
  left
  have mass : M ≤ t*T.card := le_of_not_ge small
  have pre : S.card ≤ (t-1+1)*T.card := by rw [Nat.sub_add_cancel pt,eq];exact mass
  have fr := Joint.band sub pre (fun _ h r => (mem_sdiff.mp h).2 (mem_union_left _ r)) rt
  have fv := Joint.band sub pre (fun _ h v => (mem_sdiff.mp h).2 (mem_union_right _ v)) vt
  rw [Nat.sub_add_cancel pt] at fr fv
  have present : T.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (pos.trans_le mass))
  obtain ⟨W,inside,hit,rows,vertices,rd,vd⟩ :=
    exists_band_density_block Prod.fst Prod.snd present fr fv
  let K := 1024*(Nat.log 2 (16*t*t)+1)
  have transfer {a : ℕ} {f : Fin P × Fin N → Fin a} (d : BandDensity (16*t*t) T W f) :
      M*(W.image f).card ≤ t*K*W.card*a := calc
    _ ≤ t*T.card*(W.image f).card := Nat.mul_le_mul_right _ mass
    _ = t*(T.card*(W.image f).card) := by ring
    _ ≤ t*(K*W.card*a) := Nat.mul_le_mul_left _
      (d.trans (Nat.mul_le_mul_left _ (by simpa using card_le_univ (T.image f))))
    _ = _ := by ring
  exact regularization_list_output_average_of_density_block half paths simple ok pos W
    (inside.trans sub) hit rows vertices (by unfold K; positivity : 0<t*K)
    (transfer rd) (transfer vd)

end OnlineReachabilityPreservers.Profile
