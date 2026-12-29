import VFTEmulators.ChargeDP
namespace VFTEmulators.Dual
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : Graph V}
    {b k f d : ℕ} {s : Ledger V} {h : List (Sym2 V)}
local notation "N" => Fintype.card V

omit [DecidableEq V] in
theorem graph_order (G : Graph V) : G.card ≤ N*N := by
  have inj : Function.Injective (orientation (V := V)) := by
    intro e a eq
    exact (orient_eq e).symm.trans ((congrArg (fun p : V × V => s(p.1,p.2)) eq).trans
      (orient_eq a))
  classical
  rw [← card_image_of_injective _ inj]
  exact (card_le_univ _).trans_eq (Fintype.card_prod V V)

def cells (h : List (Sym2 V)) (b q t : ℕ) :=
  (layers h b q 0).length + ∑ i ∈ range t, (layers h b q (i+1)).length *
    (1+b*(1+h.length+(layers h b q i).length))

def tabWork (h : List (Sym2 V)) (b k : ℕ) :=
  ∑ _p : V × V, ∑ _e ∈ h.toFinset, ∑ _a : Bool, ∑ i : Fin k,
    (1+cells h b (k-1-i.val) i.val+(layers h b (k-1-i.val) i.val).length)

def states (n : ℕ) := n*((n*n)*n)
def chargeBound (n b k : ℕ) :=
  let z := states n
  n*n*(n*n*(2*(k*(1+(z+k*(z*(1+b*(1+n*n+z))))+z))))

attribute [local instance] edgeType
theorem table_size (h : List (Sym2 V)) (b q t : ℕ) :
    (layers h b q t).length ≤ states N := by
  rw [layers_size]
  have hsym : Fintype.card (Sym2 V) ≤ N*N := by
    simpa using graph_order (univ : Graph V)
  simp only [Key,Fintype.card_prod,states]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsym)

theorem tab_work (nd : h.Nodup) (b k : ℕ) : tabWork h b k ≤ chargeBound N b k := by
  have len : h.length ≤ N*N := (List.toFinset_card_of_nodup nd).symm.le.trans (graph_order _)
  let z := states N
  have le (i : Fin k) : cells h b (k-1-i.val) i.val ≤ z + k*(z*(1+b*(1+N*N+z))) := by
    apply Nat.add_le_add (table_size ..)
    have a := sum_le_sum (s := range i.val) (fun t _ => Nat.mul_le_mul
      (table_size h b (k-1-i.val) (t+1)) (Nat.add_le_add_left
        (Nat.mul_le_mul_left b (Nat.add_le_add (Nat.add_le_add_left len 1)
          (table_size h b (k-1-i.val) t))) 1))
    rw [sum_const,card_range,Nat.nsmul_eq_mul] at a
    exact a.trans (Nat.mul_le_mul_right _ i.isLt.le)
  have a := sum_le_sum (s := (univ : Finset (Fin k))) fun i _ =>
    Nat.add_le_add (Nat.add_le_add_left (le i) 1) (table_size h b (k-1-i.val) i.val)
  simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at a
  unfold tabWork chargeBound
  simp only [sum_const,card_univ,Fintype.card_bool,Fintype.card_prod,Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (graph_order _) (Nat.mul_le_mul_left _ a))

theorem scale_polynomial (n g : ℕ) (hk : 0 < k) :
    generalScale n g k ≤ 4*g + (n+1)*(quotaScale k g + 1) := by
  let t := quotaScale k g
  by_contra! bad
  have no := (generalScale_exact n g hk).2 _ bad
  apply no
  refine ⟨Nat.le_add_right _ _,?_⟩
  have a : t^(k/2) ≤ (t+1)^k := (Nat.pow_le_pow_left (Nat.le_succ t) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos t) (Nat.div_le_self ..))
  calc
    _ ≤ n*(t+1)^k := Nat.mul_le_mul_left n a
    _ < (n+1)*(t+1)^k := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
    _ ≤ (n+1)^k*(t+1)^k := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
    _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left (Nat.le_add_left ..) _

end
end VFTEmulators.Dual
