import OnlineReachabilityPreservers.ZoneDuneUnique

/-! Bound all crossing deletions by twice the square of the path budget divided by the number of terminal choices, independently of return length. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Dune
open Finset
open Fork Ledger ShortFull OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}

variable {W : ℕ}

theorem perRow (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (core i).Sublist (rows i))
    (free : BridgeFree (Before rows) (h+5)) (ok : Supported rows core L) (W : ℕ) (i : Fin p) :
    (Crossing.starts core W h i).length * L ≤ ((core i).length/W+1)*p := by
  classical
  let S := (Crossing.starts core W h i).toFinset
  have use (y : S) : y.val ∈ core i ∧ Cross core W i y.val h :=
    Crossing.mem_starts.mp (List.mem_toFinset.mp y.property)
  have get (y : S) : ∃ j, ∃ c : Fin L ↪ Fin p, ∀ l : Fin L,
      ∃ z, Ticket rows core W h i j (c l) y.val z := by
    obtain ⟨j,idle,c,g⟩ := ok (use y).1
    refine ⟨j,c,fun l => ?_⟩
    obtain ⟨quiet,z,step,on,one⟩ := g l
    exact ⟨z,(use y).1,(use y).2,step,on,one,idle,quiet⟩
  choose j c g using get
  let slot (y : S) : Fin ((core i).length/W+1) :=
    ⟨block core W i y.val,Nat.lt_succ_of_le (Nat.div_le_div_right
      (List.idxOf_lt_length_of_mem (use y).1).le)⟩
  let key (t : S × Fin L) := (slot t.1,c t.1 t.2)
  have inj : Function.Injective key := by
    rintro ⟨y,l⟩ ⟨w,m⟩ eq
    have last : c y l = c w m := congrArg Prod.snd eq
    have start : slot y = slot w := congrArg Prod.fst eq
    obtain ⟨z,s⟩ := g y l
    obtain ⟨v,t⟩ := g w m
    rw [last] at s
    obtain rfl := Subtype.ext (s.unique ss sub free t (congrArg Fin.val start))
    rw [(c y).injective last]
  have nd : (Crossing.starts core W h i).Nodup := List.filter_sublist.nodup ((sub i).nodup (ss i))
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,S,
    List.toFinset_card_of_nodup nd] using Fintype.card_le_of_injective key inj

theorem count (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (core i).Sublist (rows i))
    (free : BridgeFree (Before rows) (h+5)) (ok : Supported rows core L)
    (space : (∑ i, (core i).length) ≤ p*W) (pos : 0 < W) :
    Crossing.cost core W h * L ≤ 2*p^2 := by
  have size : (∑ i, ((core i).length/W+1)) ≤ 2*p := by
    have t : (∑ i, (core i).length/W) ≤ p := by
      apply Nat.le_of_mul_le_mul_right _ pos
      rw [sum_mul]
      exact (sum_le_sum (fun _ _ => Nat.div_mul_le_self _ _)).trans space
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  have bound := sum_le_sum (s := univ) fun i _ => perRow ss sub free ok W i
  rw [← sum_mul,← sum_mul] at bound
  exact bound.trans ((Nat.mul_le_mul_right p size).trans_eq (by ring))

end OnlineReachabilityPreservers.Detour.Dune
