import RestorableShortestPaths.ReceivedClock

/-! # Theorem 35 on a polynomially indexed CONGEST workload

Local fair bits drive the clock construction. Each physical directed port
carries one bounded bit string or silence per slot. Jobs may branch on
their messages. The standalone congestion bound is only used in the proof.
The parameters supplied to the algorithm are bounds on congestion and
dilation, as in the cited scheduling theorem.
-/

namespace RestorableShortestPaths.Schedule

open Parameters
variable {n m d a b c C p : Nat} {S P : Type*}

theorem run_congr (B : BlackBox.Program n m S P) (A : Padding.Flood.Ports n)
    (T U : BlackBox.Times n m) (cap : Nat) (he : ∀ i v r, r < d → T i v r = U i v r)
    (t : Nat) : BlackBox.run B A T d cap t = BlackBox.run B A U d cap t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have offer (v u : Fin n) : BlackBox.offer (d := d) B A T (BlackBox.run B A U d cap t) t u v =
        BlackBox.offer B A U (BlackBox.run B A U d cap t) t u v := by
      funext z
      unfold BlackBox.offer
      cases hx : BlackBox.decode z with
      | mk i r => simp only [he i u r.val r.isLt]
    simp only [BlackBox.run,ih,offer]

def costConstant (a c : Nat) := 2*(16*(c+2)*(c+a+25)+3*(c+a+12))+3*(c+a+12)

theorem total_cost {d : Nat} (hd : 0 < d) (n a c C : Nat) :
    slots n a c d C ≤ 48*C+costConstant a c*d*(ell n)^2 := by
  apply (slot_bound ..).trans
  let t := ell n
  have ht : 1 ≤ t := Nat.le_add_left 1 _
  have htt : t ≤ d*t^2 := by
    apply (show t ≤ t^2 by simpa [pow_two] using Nat.mul_le_mul_left t ht).trans
    simpa using Nat.mul_le_mul_right (t^2) (show 1 ≤ d by omega)
  let K := 16*(c+2)*(c+a+25)+3*(c+a+12)
  have h₂ : K*(d+1)*t^2 ≤ 2*K*d*t^2 := by
    have hl := Nat.mul_le_mul_right (K*t^2) (show d+1 ≤ 2*d by omega)
    nlinarith only [hl]
  change 48*C+K*(d+1)*t^2+3*((c+a+12)*t) ≤ 48*C+(2*K+3*(c+a+12))*d*t^2
  nlinarith only [h₂,Nat.mul_le_mul_left (3*(c+a+12)) htt]

/-- The fixed public clock reserves the same number of slots for every draw.
The last line identifies what each physical vertex actually returns. -/
theorem theorem35 [NeZero n] {G : Graph (Fin n)} (A : Padding.Flood.Ports n)
    (hA : ∀ v u, u ∈ A v ↔ G.adj v u) (hn : 2 ≤ n)
    (B : BlackBox.Program n m S (Fin p)) (c a b C d : Nat)
    (hm : m ≤ n^a) (hd : d ≤ n^a) (hc : C ≤ n^a) (hd₀ : 0 < d)
    (hp : p ≤ 2^(b*ell n)) (load : ∀ u v, u ∈ A v → (∑ i,(Private.trace B A d u v i).card) ≤ C) :
    let k := degree n a c
    let w := rawWidth n m a c C
    ∃ bad : Finset (Private.Draw n k w c),
      bad.card*n^c ≤ Fintype.card (Private.Draw n k w c) ∧
      setup n a c d ≤ 32*(c+2)*(c+a+25)*d*(ell n)^2 ∧
      3*k*(d+buckets n a c C+1) ≤ 48*C+9*(c+a+12)*d*ell n ∧
      slots n a c d C ≤ 48*C+costConstant a c*d*(ell n)^2 ∧
      (∀ x : Fin (m*d) × Option (Fin p), (Wire.encode x).length ≤ (2*a+b+2)*ell n) ∧
      (∀ (i : Fin (Private.layerCount n c)) (x : Private.Draw n k w c) (v : Fin n) t bs,
        Setup.layer A i x d v t = some bs → bs.length ≤ (a+100*(c+2)+10)*ell n) ∧
      ∀ x ∉ bad, ∀ (j : Fin m) (v : Fin n),
        let T := Setup.physical (m := m) A x d
        setup n a c d+3*k*(T j v d) ≤ slots n a c d C ∧
        BlackBox.localState B A (Wire.run B A T d (3*k) (T j v d)) j v d = BlackBox.alone B A j d v := by
  intro k w
  let Q := buckets n a c C
  let N := modulus n m a c C
  let id := @Parameters.id n a c C m
  have hid : Function.Injective id := Fin.castLE_injective _
  have hN : Q*Private.copiesPer n c ≤ N :=
    (Nat.le_max_right m _).trans ((Nat.le_succ _).trans (prime_spec _).2.1.le)
  have hk : 0 < k := by unfold k degree ell;positivity
  have hw : N*((Private.layerCount n c*n)*k) ≤ 2^w := Nat.le_of_lt Nat.lt_log2_self
  obtain ⟨bad,ht,correct⟩ := Private.simulation (d := d) (Q := Q) (c := c) (k := k) (w := w) A hA hn B id hid
    (fun u v hu => (Nat.mul_le_mul_left 16 (load u v hu)).trans (sufficient n a c C))
    hk (Nat.zero_lt_succ _) hN hw (horizon hn hd hc)
  refine ⟨bad,ht,?_,?_,total_cost hd₀ ..,Wire.packet_width hm hd hp,?_,?_⟩
  · apply (layer_setup_bound ..).trans
    nlinarith only [Nat.mul_le_mul_right (16*(c+2)*(c+a+25)*(ell n)^2) (show d+1 ≤ 2*d by omega)]
  · apply (execution_bound ..).trans
    dsimp only [degree]
    nlinarith only [Nat.mul_le_mul_right (3*(c+a+12)*ell n) (show d+2 ≤ 3*d by omega)]
  · intro i x v t bs he
    exact (Setup.wire_width A i x d v t bs he).le.trans (Wire.setup_width hn hm hd hc)
  · intro x hx j v
    let T := Setup.physical (m := m) A x d
    let U := Private.launch A id d Q x
    have he (i v r) (hr : r ≤ d) : T i v r = U i v r := Setup.physical_eq hA x d i v r hr
    have htime : U j v d ≤ d+Q := by
      dsimp only [U,Private.launch]
      rw [Private.clock_exact hA]
      exact Private.max_time .. 
    change setup n a c d+3*k*(T j v d) ≤ slots n a c d C ∧ _
    constructor
    · unfold slots
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_left
      rw [he j v d le_rfl]
      omega
    · change BlackBox.localState B A (Wire.run B A T d (3*k) (T j v d)) j v d = _
      rw [Wire.run_eq,run_congr B A T U _ (fun i u r hr => he i u r hr.le), he j v d le_rfl]
      exact correct x hx j v

/-- A zero-round black box emits its initialized state locally. -/
theorem zero_dilation (B : BlackBox.Program n m S P) (A : Padding.Flood.Ports n) (i : Fin m) (v : Fin n) :
    B.start i v = BlackBox.alone B A i 0 v := rfl

/-- On an edgeless graph, every job runs locally without physical slots. -/
def isolated (B : BlackBox.Program n m S P) (i : Fin m) (v : Fin n) : Nat → S
  | 0 => B.start i v
  | r+1 => B.update i r v (isolated B i v r) (fun _ => none)

theorem no_ports (B : BlackBox.Program n m S P) (A : Padding.Flood.Ports n)
    (empty : ∀ v, A v = ∅) (i : Fin m) (v : Fin n) (r : Nat) :
    isolated B i v r = BlackBox.alone B A i r v := by
  induction r with
  | zero => rfl
  | succ r ih => simp [isolated,BlackBox.alone,empty,ih]

theorem small_network {G : Graph (Fin n)} (A : Padding.Flood.Ports n)
    (hA : ∀ v u, u ∈ A v ↔ G.adj v u) (hn : n ≤ 1)
    (B : BlackBox.Program n m S P) (i : Fin m) (v : Fin n) (r : Nat) :
    isolated B i v r = BlackBox.alone B A i r v := by
  apply no_ports
  intro y
  apply Finset.eq_empty_of_forall_notMem
  intro z hz
  have he : z = y := by apply Fin.ext;have := z.isLt;have := y.isLt;omega
  exact G.loopless (he ▸ (hA y z).mp hz)

end RestorableShortestPaths.Schedule

