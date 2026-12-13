import OnlineReachabilityPreservers.WideTangent
import OnlineReachabilityPreservers.FixedVertexFrozen

/-! Failure of length clipping anywhere in a wide rectangle strictly
increases the seventh-power score at a smaller path budget. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Wide
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k X M q v : ℕ}

theorem restrict_vertices (fit : 32*v ≤ 33*n) (rows : Fin q → List (Fin v))
    (ss : ∀ i, (rows i).Nodup) (ok : BridgeFree (Before rows) k) :
    ∃ small : Fin q → List (Fin n), (∀ i, (small i).Nodup) ∧ BridgeFree (Before small) k ∧
      32*(∑ i, (rows i).length) ≤ 33*(∑ i, (small i).length) := by
  let S := pieceIncidences rows univ
  obtain ⟨A,_,size,keep⟩ := trim_weights_ratio (univ : Finset (Fin v))
    (projectionFiberCard S Prod.snd) (by decide : 32 ≤ 33) (by simpa using fit :
      32*(univ : Finset (Fin v)).card ≤ 33*n)
  let T := S.filter fun x => x.2 ∈ A
  have sub : T.image Prod.snd ⊆ A := by
    intro i h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hx).2
  obtain ⟨part,sp,fp,total⟩ := power_restrict_incidences (half := false) (k := k)
    rows ss ok T (filter_subset _ _)
  obtain ⟨out,nd,legal,mass⟩ := exists_disjoint_copies_with_budgets (t := 1)
    part sp fp (by rw [one_mul]; exact (card_le_card sub).trans size)
      (by simpa using card_le_univ (T.image Prod.fst) : 1*(T.image Prod.fst).card ≤ q)
    (N := n)
  refine ⟨out,nd,legal,?_⟩
  rw [mass,one_mul,total,← pieceIncidences_card ss univ]
  unfold projectionFiberCard at keep
  rw [sum_card_fiberwise_eq_card_filter,sum_card_fiberwise_eq_card_filter] at keep
  simpa [S,T] using keep

theorem gain (paths : Fin p → List (Fin n)) (hp : 0 < p)
    (mass : (∑ i, (paths i).length) = M) (dense : 40*p ≤ M)
    (loss : 7*M < 15*listLengthExcess paths (4*M/p)) :
    ∃ S : Finset (Fin p), 0 < S.card ∧ S.card < p ∧
      7*M < 15*(∑ i ∈ S, (paths i).length) ∧
      16*33^7*M^7*S.card^2 < 32^7*(∑ i ∈ S, (paths i).length)^7*p^2 := by
  let L := 4*M/p
  let S := univ.filter fun i => L < (paths i).length
  let T := ∑ i ∈ S, (paths i).length
  have eq : listLengthExcess paths L+S.card*L = T :=
    listLengthExcess_add_count_mul paths L
  change 7*M < 15*listLengthExcess paths L at loss
  have high : 7*M < 15*T := by omega
  have gain : 16*33^7*M^7*S.card^2 < 32^7*T^7*p^2 := by
    by_contra! bad
    have tangent := Wide.tangent bad
    have width : 2058*M ≤ 525*L*p := by
      have floor : 4*M < (L+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self L)
      linarith
    rw [← eq] at tangent
    linarith [Nat.mul_le_mul_right S.card width,Nat.mul_lt_mul_of_pos_right loss hp,Nat.zero_le (M*p)]
  have small : T ≤ M := (sum_le_sum_of_subset (subset_univ S)).trans_eq mass
  have pos : 0 < S.card := by
    by_contra! h
    have zero : T = 0 := by simp [T,card_eq_zero.mp (show S.card = 0 by omega)]
    omega
  exact ⟨S,pos,lt_of_not_ge fun h => gain.not_ge
    (Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left small _)) (Nat.pow_le_pow_left h _)),high,gain⟩


theorem transfer {a T W : ℕ} (near : q ≤ 4*p)
    (gain : 16*33^7*M^7*a^2 < 32^7*T^7*q^2) (keep : 32*T ≤ 33*W) :
    M^7*a^2 < W^7*p^2 := by
  apply (mul_lt_mul_iff_right₀ (show 0 < 16*(33:ℕ)^7 by positivity)).mp
  calc
    _ = 16*33^7*M^7*a^2 := by ring
    _ < 32^7*T^7*q^2 := gain
    _ = (32*T)^7*q^2 := by ring
    _ ≤ (33*W)^7*(4*p)^2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left keep _) (Nat.pow_le_pow_left near _)
    _ = _ := by ring

theorem shrink (near : q ≤ 4*p) (upper : 32*v ≤ 33*n)
    (hp : 0 < q) (fit : q ≤ n) (paths : Fin q → List (Fin v))
    (ss : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) k)
    (mass : (∑ i, (paths i).length) = M) (dense : 40*n ≤ M)
    (loss : 7*M < 15*listLengthExcess paths (4*M/q)) :
    ∃ a < p, 0 < a ∧ ∃ rows : Fin a → List (Fin n), (∀ i, (rows i).Nodup) ∧
      BridgeFree (Before rows) k ∧ 8*(n+a) < ∑ i, (rows i).length ∧
      M^7*a^2 < (∑ i, (rows i).length)^7*p^2 := by
  obtain ⟨S,pos,fewer,heavy,gain⟩ := Wide.gain paths hp mass (by omega) loss
  let e := S.orderEmbOfFin rfl
  let part := paths ∘ e
  have sub : BridgeFree (Before part) k := by
    intro j size
    exact ⟨fun b => (free size).false (b.mapPaths e e.injective (fun _ _ _ h => h))⟩
  have eq : (∑ i ∈ S, (paths i).length) = ∑ i, (part i).length := by
    conv_lhs => rw [← S.map_orderEmbOfFin_univ rfl,sum_map]
    rfl
  have small : (∑ i, (part i).length) ≤ M :=
    eq.symm.trans_le ((sum_le_sum_of_subset (subset_univ S)).trans_eq mass)
  rw [eq] at gain heavy
  have cut : S.card < p := by
    have h := transfer near gain (show 32*(∑ i, (part i).length) ≤ 33*M by omega)
    exact lt_of_not_ge fun le => h.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))
  obtain ⟨rows,simple,ok,keep⟩ := restrict_vertices upper part (fun i => ss _) sub
  exact ⟨S.card,cut,pos,rows,simple,ok,by omega,transfer near gain keep⟩
end OnlineReachabilityPreservers.Wide
