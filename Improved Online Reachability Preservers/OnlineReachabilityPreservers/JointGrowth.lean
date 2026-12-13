import OnlineReachabilityPreservers.JointRemainder

/-! At either cutoff convention, any fixed gain above linear growth
suffices for constant retention at the output averages. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Joint
open Finset
variable {n p N P k B r C : ℕ} {half : Bool}

def loss (C r : ℕ) := 25600*((r+1)*(1024*(Nat.log 2 (16*((r+2)*C)*(r+1))+1)))

theorem growth (paths : Fin P → List (Fin N))
    (simple : ∀ i, (paths i).Nodup) (ok : localOrderAdmissible half k paths)
    (pc : 0 < C) (nu : N ≤ C*n) (pu : P ≤ C*p)
    (top : ∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) →
      localOrderAdmissible half k other → (∑ i, (other i).length) ≤ B)
    (pos : 0 < ∑ i, (paths i).length)
    (gain : (r+2)*C*B ≤ r*∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ N, ∃ q ≤ P, ∃ out : Fin q → List (Fin v),
      (∀ i, (out i).Nodup) ∧ localOrderAdmissible half k out ∧
      M ≤ loss C r*(∑ i, (out i).length) ∧
      (∑ i, (out i).length) ≤ M ∧ listOutputAverageCaps out := by
  intro M
  obtain ⟨T,sub,mass,fr,fv⟩ := remainder paths simple ok pc nu pu top pos gain
  rw [pieceIncidences_card simple univ] at mass
  change M ≤ _ at mass
  change 0<M at pos
  have present : T.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (pos.trans_le mass))
  obtain ⟨V,inside,hit,rows,vertices,rd,vd⟩ :=
    exists_band_density_block Prod.fst Prod.snd present fr fv
  let D := 16*((r+2)*C)*(r+1)
  let K := 1024*(Nat.log 2 D+1)
  have transfer {a : ℕ} {f : Fin P × Fin N → Fin a} (d : BandDensity D T V f) :
      M*(V.image f).card ≤ (r+1)*K*V.card*a := calc
    _ ≤ (r+1)*T.card*(V.image f).card := Nat.mul_le_mul_right _ mass
    _ = (r+1)*(T.card*(V.image f).card) := by ring
    _ ≤ (r+1)*(K*V.card*a) := Nat.mul_le_mul_left _
      (d.trans (Nat.mul_le_mul_left _ (by simpa using card_le_univ (T.image f))))
    _ = _ := by ring
  exact regularization_list_output_average_of_density_block half paths simple ok pos V
    (inside.trans sub) hit rows vertices (by unfold K; positivity : 0<(r+1)*K)
    (transfer rd) (transfer vd)

theorem growth_distinct (paths : Fin P → List (Fin N))
    (inj : Function.Injective paths) (ne : ∀ i, paths i ≠ [])
    (simple : ∀ i, (paths i).Nodup) (two : 2 ≤ k) (ok : localOrderAdmissible half k paths)
    (hn : 0 < N) (hp : 0 < P) (dense : N ≤ ∑ i, (paths i).length)
    (pc : 0 < C) (nu : N ≤ C*n) (pu : P ≤ C*p)
    (top : ∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) →
      localOrderAdmissible half k other → (∑ i, (other i).length) ≤ B)
    (gain : (r+2)*C*B ≤ r*∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ N, ∃ q ≤ P, ∃ out : Fin q → List (Fin v), Function.Injective out ∧
      (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧ localOrderAdmissible half k out ∧
      M ≤ 18*loss C r*(∑ i, (out i).length) ∧
      (∑ i, (out i).length) ≤ M ∧ listOutputAverageCaps out :=
  regularization_list_output_average_distinct_of_indexed_with_retention (half:=half)
    (retention:=loss C r) paths inj ne simple ok two hn hp dense
    (fun _ => growth paths simple ok pc nu pu top (hn.trans_le dense) gain)

end OnlineReachabilityPreservers.Joint
