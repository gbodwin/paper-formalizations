import NetDescent
namespace GreedyShortcuts.ChainDistance.Context
open Finset DirectedPaths
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)
variable {H : Finset (V × V)} {s : V} {δ g m F : ℕ}

theorem transfer_iter (hH : H ⊆ candidates T.G) (hc : T.RawCap H g)
    (hδ : 0 < δ) (hf : 1 ≤ F) (hg : g < F*δ^3)
    (w R U n : ℕ) (hw : δ ≤ w) (hr : 16*w ≤ R) (hu : F*δ ≤ U)
    {v : V} (hv : (s,v) ∈ T.important) (hx : (T.incoming H s v R).card ≤ U)
    (hroom : n*δ < T.distance H s v) :
    ∃ a, (s,a) ∈ T.important ∧ T.distance H s a + n*δ = T.distance H s v ∧
      (T.incoming H s a (R+n*(4*w))).card ≤ (4*F)^n*U := by
  induction n with
  | zero => exact ⟨v,hv,by simp,by simpa using hx⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hroom
    obtain ⟨t,ht,he,hX⟩ := ih (by omega)
    obtain ⟨a,ha,he',ht',pay⟩ := T.pays_predecessor hH hc ht hδ (by omega)
    have hU : F*δ ≤ (4*F)^n*U :=
      hu.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
    have hstep := T.incoming_transfer hH pay ht' _ w F _ hδ hw (hr.trans (Nat.le_add_right ..))
      hg.le hf hU hX
    refine ⟨a,ha,by rw [Nat.succ_mul]; omega,?_⟩
    rw [Nat.succ_mul,Nat.add_assoc R (n*(4*w)) (4*w) |>.symm,pow_succ',Nat.mul_assoc]
    exact hstep

theorem transfer_grow (hH : H ⊆ candidates T.G) (hc : T.RawCap H g)
    (hδ : 0 < δ) (hf : 1 ≤ F) (hg : g < F*δ^3) (J : ℕ)
    {v : V} (hv : (s,v) ∈ T.important) (hx : (T.incoming H s v (16*δ)).card ≤ F*δ)
    (hroom : 4*J*δ < T.distance H s v) :
    ∃ a, (s,a) ∈ T.important ∧ T.distance H s a + 4*J*δ = T.distance H s v ∧
      (T.incoming H s a (16*(2^J*δ))).card ≤ (4*F)^(4*J)*(F*δ) := by
  induction J with
  | zero => exact ⟨v,hv,by simp,by simpa using hx⟩
  | succ J ih =>
    rw [Nat.mul_succ,Nat.add_mul] at hroom
    obtain ⟨t,ht,he,hX⟩ := ih (by omega)
    have hw : δ ≤ 2^J*δ := Nat.le_mul_of_pos_left _ (by positivity)
    have hU : F*δ ≤ (4*F)^(4*J)*(F*δ) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    obtain ⟨a,ha,he',hstep⟩ := T.transfer_iter hH hc hδ hf hg _ _ _ 4 hw le_rfl hU ht hX (by omega)
    refine ⟨a,ha,by rw [Nat.mul_succ,Nat.add_mul]; omega,?_⟩
    rw [show 16*(2^(J+1)*δ) = 16*(2^J*δ)+4*(4*(2^J*δ)) by ring,
      show 4*(J+1) = 4 + 4*J by ring,pow_add,Nat.mul_assoc]
    exact hstep

theorem dense_step (hH : H ⊆ candidates T.G) (hc : T.RawCap H g)
    (hδ : 0 < δ) (hf : 1 ≤ F) (hg : g < F*δ^3) (hm : 0 < m)
    (hd : T.Dense H s g m (32*δ)) (J q : ℕ) (hJ : 2^J = 4*F)
    (hn : (q^2+1)*(4*F)^(4*J+1) < 2^q) :
    T.Dense H s g (m + 2*(32*δ) + 4*(32*δ)*q^2 + (4*J+1)*δ) (16*δ) := by
  intro v hv hr
  by_contra! hlo
  have hx : (T.incoming H s v (16*δ)).card ≤ F*δ := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < δ*δ by positivity)
    apply le_trans (Nat.mul_le_mul_left _ (show δ*δ ≤ 16*δ*(16*δ) from
      Nat.mul_le_mul (by omega) (by omega)))
    exact (hlo.trans hg.le).trans_eq (by ring)
  rw [Nat.add_mul,one_mul] at hr
  obtain ⟨a,ha,he,hA⟩ := T.transfer_grow hH hc hδ hf hg J hv hx (by omega)
  obtain ⟨z,hz,he',hza,pay⟩ := T.pays_predecessor hH hc ha hδ (by omega)
  have hbound : (T.incoming H s a (64*F*δ)).card ≤ (4*F)^(4*J+1)*δ := by
    rw [hJ,show 16*(4*F*δ) = 64*F*δ by ring] at hA
    rw [pow_succ,Nat.mul_assoc ((4*F)^(4*J))]
    exact hA.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
  have hlt := T.compressed_descent hH hc hz hm hd hδ pay hza F _ q hf hg hbound hn
  omega
end GreedyShortcuts.ChainDistance.Context
