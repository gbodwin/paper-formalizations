import OnlineReachabilityPreservers.ZoneDuneTrim

/-! The full cutoff survives the path split. The retained mass is quantified relative to the original budgets and original mass. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Dune
open Finset
open Fork Ledger ShortFull OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}
theorem width (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) (h+5)) (large : 2 ≤ h)
    (room : Region n p) (hp : 0 < p) (tall : 8*n ≤ M)
    (mass : (∑ i, (rows i).length) = M) :
    ∃ (H : Finset (Fin n)) (q : ℕ) (_ : q ≤ p) (out : Fin q → List (Fin n)),
      (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) (h+5) ∧
      (∀ i, ∀ v ∈ out i, v ∈ H) ∧ (∀ i, (out i).length ≤ 4*M/p) ∧
      (∑ i, (out i).length) ≤ M ∧
      Paid n H.card M (∑ i, (out i).length) := by
  classical
  let W := 4*M/p
  have pn : p ≤ n := (Nat.le_mul_of_pos_left p (by decide : 0 < 40000)).trans room.1
  have pos : 0 < W := Nat.div_pos (by omega) hp
  have cap : 31*M ≤ 8*(W*p) := capacity hp (by omega)
  obtain ⟨L,positive,tail,small⟩ := scale room hp tall
  obtain ⟨H,R,part,mem,ok,rich,kept⟩ := richPart rows ss free
  rw [mass] at kept
  have simple i := (part i).nodup (ss i)
  obtain ⟨r,take,ready,keep⟩ := second simple ok rich H mem positive
  have initial := share tall (by simpa using card_le_univ H) kept tail keep
  have nd i := (take i).nodup (simple i)
  have inside i v (on : v ∈ r i) := mem i v ((take i).subset on)
  have legal : BridgeFree (Before r) (h+5) := by
    intro t size
    exact ⟨fun b => (ok size).false (b.mapPaths id Function.injective_id
      (fun i _ _ step => listBefore_of_sublist (simple i) (take i) step))⟩
  have upper : (∑ i, (r i).length) ≤ M :=
    (sum_le_sum (fun i _ => ((take i).trans (part i)).length_le)).trans_eq mass
  have charge : 1000 * Crossing.cost r W h ≤ M := by
    have space : (∑ i, (r i).length) ≤ p*W := by rw [mul_comm];omega
    have bound := count simple take ok ready space pos
    apply Nat.le_of_mul_le_mul_right _ positive
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 1000 bound).trans small
  obtain ⟨pieces,sub,full,eq⟩ := Crossing.split nd legal large W
  obtain ⟨B,fit,paid⟩ := trim nd pos (by omega) initial cap upper pieces sub eq charge
  let J := ListBlockIndex r W
  let q := B.card
  let e : Fin q ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let f : Fin q ↪ J := e.toEmbedding.trans (Function.Embedding.subtype _)
  let out i := pieces (f i)
  have size : (∑ i, (out i).length) = ∑ i ∈ B, (pieces i).length := by
    exact (e.sum_comp (fun i : B => (pieces i.val).length)).trans (B.sum_coe_sort (fun i => (pieces i).length))
  refine ⟨H,q,fit,out,?_,?_,?_,?_,?_,?_⟩
  · exact fun i => (sub (f i)).nodup (List.filter_sublist.nodup (nd _))
  · intro d le
    exact ⟨fun b => (full le).false (b.mapPaths f f.injective (fun _ _ _ step => step))⟩
  · intro i v on
    exact inside _ v (mem_localPathBlock.mp ((sub (f i)).subset on)).1
  · exact fun i => (sub (f i)).length_le.trans (localPathBlock_length _ (nd _) pos _)
  · rw [size]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => Nat.zero_le _)).trans
      ((Nat.le_add_right _ _).trans (eq.trans_le upper))
  rw [size]
  exact paid

end OnlineReachabilityPreservers.Detour.Dune
