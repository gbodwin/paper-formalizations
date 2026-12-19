import OnlineReachabilityPreservers.WindowStripAssembly

/-! Choose all parameters for the example. The block count and mean
scale use the slack factors eight for the slots and two for the target. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowStrip

private theorem landing {x D h : ℕ} (wide : 6 ≤ D) (ph : 0 < h) (lo : 4^h*D ≤ x) :
    4^(x%h+1) ≤ x/D ∧ (x/D - 4^(x%h+1))*D + 6 ≤ x := by
  have e : 4^(x%h+1) ≤ x/D :=
    (Nat.pow_le_pow_right (by decide : 0 < (4:ℕ)) (Nat.mod_lt x ph)).trans
      ((Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr lo)
  have pos : 0 < 4^(x%h+1) := by positivity
  refine ⟨e,?_⟩
  calc
    _ ≤ (x/D - 4^(x%h+1))*D + D := Nat.add_le_add_left wide _
    _ = (x/D - 4^(x%h+1)+1)*D := by rw [add_mul,one_mul]
    _ ≤ x/D*D := Nat.mul_le_mul_right D (by omega)
    _ ≤ x := by rw [mul_comm];exact Nat.mul_div_le ..

private theorem realize {c r m d D K S B W : ℕ} (g : Profile c r W m d D K S B)
    (pm : 0 < m) (wide : 6 ≤ D) (mdef : m = 4^(K*K)*D)
    (ratio : 16*r ≤ d) (fit : d ≤ W) (pref : 16*m ≤ W) : Obstruction c r := by
  let N := W-1
  let t := W-m
  have eq : N+1 = W := by unfold N;omega
  have len : m+t = N+1 := by unfold t;omega
  have tail : 15*(N+1) ≤ 16*t := by unfold t;omega
  let a := fun j : Fin t => ((m+j.val)/D - 4^((m+j.val)%(K*K)+1))*D
  have far (j : Fin t) : a j + 6 ≤ m+j.val :=
    (landing wide (Nat.mul_pos g.pk g.pk)
      (show 4^(K*K)*D ≤ m+j.val by rw [← mdef];omega)).2
  let p : Pattern N t :=
    ⟨fun j high => if high then ⟨m+j.val,by omega⟩ else ⟨a j,by have := far j;omega⟩,far⟩
  have big := g.big
  have : NeZero d := ⟨by omega⟩
  have : Fact (1 < d) := ⟨by omega⟩
  exact p.assemble (show Profile c r (N+1) m d D K S B by rw [eq];exact g)
    pm len ratio (fit.trans_eq eq.symm) tail (fun _ => rfl) (fun _ => rfl)

open Finset

/-- Even allowing arbitrary redistribution of the mass targets does not
make the two-score test work on every qualifying repair. Here the repair
is the identity. This leaves open the choice of a different repair and
does not disprove the regularization claim of Lemma 23. -/
theorem no_uniform_target_redistribution (c r : ℕ) :
  ∃ n p : ℕ, 0 < n ∧ 0 < p ∧ ∃ rows : Fin p → List (Fin n),
    Function.Injective rows ∧ (∀ i, 2 ≤ (rows i).length ∧ (rows i).Nodup) ∧
    n ≤ ∑ i, (rows i).length ∧ p ≤ ∑ i, (rows i).length ∧
    HalfBridgeFree (SourceAudit.BeforeIn rows) 6 ∧
    (∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y) ∧
    (∀ P z B, ¬ SharedDeparture rows P z B) ∧
    (∑ i, (rows i).length) + (univ.filter fun i => rows i ≠ []).card ≤
      10 * (∑ i, (rows i).length) ∧
    ¬ ∃ target : Fin p → ℕ, (∑ i, (rows i).length) ≤ ∑ i, target i ∧
      ∀ i, HalfSixRowPacking rows i ((∑ j, (rows j).length)/p) c r (target i) := by
  change Obstruction c r
  let K := 16*(8*c+1)*(2*r+1)
  have large : 16 ≤ K := by unfold K; nlinarith
  have pk : 0 < K := by omega
  let h := K*K
  have ph : 0 < h := Nat.mul_pos pk pk
  let B := K*4^h
  have pb : 0 < B := by unfold B; positivity
  let S := 8*c*(1+B*K)+1
  have ps : 0 < S := Nat.succ_pos _
  let D := h*S
  let L := K*S
  have high : 16 ≤ L := large.trans (Nat.le_mul_of_pos_right K ps)
  have wide : 6 ≤ D := by
    have : K ≤ D := (Nat.le_mul_of_pos_right K pk).trans (Nat.le_mul_of_pos_right h ps)
    omega
  let m := 4^h*D
  have pm : 6 ≤ m := wide.trans (Nat.le_mul_of_pos_left D (by positivity : 0 < 4^h))
  have pref : K*m = B*D := by unfold m B;exact (Nat.mul_assoc ..).symm
  have cover : 16*m ≤ B*D := (Nat.mul_le_mul_right _ large).trans_eq pref
  have ratio : 16*r ≤ L := by
    have : 16*r ≤ K := by unfold K;nlinarith
    exact this.trans (Nat.le_mul_of_pos_right K ps)
  have fit : L ≤ B*D := by
    have e : B*D = (B*K)*L := by unfold D h L;ring
    exact (Nat.le_mul_of_pos_left L (Nat.mul_pos pb pk)).trans_eq e.symm
  have g : Profile c r (B*D) m L D K S B :=
    ⟨pb,ps,pk,rfl,Nat.le_succ _,pref,rfl,rfl,rfl,high,
      fun _ lo _ => (landing wide ph lo).1⟩
  exact realize g (by omega) wide rfl ratio fit cover

end OnlineReachabilityPreservers.WindowStrip
