import Envelope
set_option autoImplicit false
namespace Bridge.Clean
variable {o : Bool} {n p k T q U B : Nat}

theorem Feasible.area (h : Feasible o n p k T) : T ≤ p*n := by
  obtain ⟨_,_,_,_,_,_,_,_,d,_,rfl,rfl,rfl⟩ := h
  exact d.area

def opposed (n : Nat) : Edge Nat Nat :=
  fun i x y => x < n ∧ y < n ∧ ((i = 0 ∧ x < y) ∨ (i = 1 ∧ y < x))

theorem opposedFree (A : Nat → Nat → Prop) : Free (opposed n) A k := by
  intro r m v e _ w
  have h := w.pos
  have r0 := w.river
  have a := w.step 0 h
  have ne := w.diff 0 h
  unfold opposed at r0 a
  by_cases big : 1 < m
  · have b := w.step 1 big
    unfold opposed at b
    have := w.diff 1 big
    have := w.paths 0 1 (by omega) big
    omega
  rw [show m = 1 by omega] at r0
  rw [show 0+1 = 1 by rfl] at a
  omega

def twin (n : Nat) : Rows Nat Nat :=
  (List.range n).map (Prod.mk 0) ++ (List.range n).map (Prod.mk 1)

theorem inTwin {i x : Nat} : inc (twin n) i x ↔ i < 2 ∧ x < n := by
  simp [inc,twin]
  omega

theorem twinData (hp : 2 ≤ p) :
    Data (opposed n) (twin n) (List.range p) (List.range n) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,List.nodup_range,List.nodup_range,?_,?_⟩
  · unfold opposed; intros; omega
  · unfold opposed; intros; omega
  · simp only [inTwin,opposed]; intros; omega
  · simp only [inTwin,opposed]; intros; omega
  · apply List.nodup_append.mpr
    refine ⟨mapDistinct List.nodup_range (fun _ _ _ _ h => (Prod.mk.inj h).2),
      mapDistinct List.nodup_range (fun _ _ _ _ h => (Prod.mk.inj h).2),?_⟩
    intro a ha b hb eq; subst b
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,h⟩ := List.mem_map.mp hb
    exact Nat.noConfusion (Prod.mk.inj h).1
  · rintro ⟨i,x⟩ h
    exact List.mem_range.mpr (Nat.lt_of_lt_of_le (inTwin.mp h).1 hp)
  · rintro ⟨i,x⟩ h
    exact List.mem_range.mpr (inTwin.mp h).2

theorem twinSize : (twin n).length = 2*n := by simp [twin,Nat.two_mul]

theorem twinFeasible (o : Bool) (n p k : Nat) (hp : 2 ≤ p) :
    Feasible o n p k (2*n) := by
  let A : Nat → Nat → Prop := if o then (· < ·) else All
  refine ⟨Nat,Nat,opposed n,A,twin n,List.range p,List.range n,?_,twinData hp,
    opposedFree A,List.length_range,List.length_range,twinSize⟩
  cases o
  · rfl
  · exact (show Strict (fun x y : Nat => x < y) from
      ⟨Nat.lt_irrefl,fun _ _ _ => Nat.lt_trans,fun _ _ => Nat.lt_or_gt_of_ne⟩)

theorem Result.weaken (h : Result o n q k U B) {C : Nat}
    (size : q ≤ p) (lo : U ≤ T) (hi : B*T ≤ C*U) (pos : 0 < B) :
    Result o n p k T C := by
  obtain ⟨Q,W,E,A,s,l,r,a,b,m,d,f,t,u,w,L,R⟩ := h
  refine ⟨Q,W,E,A,s,l,r,a,b,m,d,f,Nat.le_trans t lo,?_,Nat.le_trans w size,L,R⟩
  apply Nat.le_of_mul_le_mul_left _ pos
  apply Nat.le_trans hi
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ u

theorem smallBudget (opt : Maximum o n p k T) (hn : 0 < n) (hp : 0 < p)
    (small : p ≤ 4) : Result o n p k T 4 := by
  have bound := opt.2 p (seed o n p k hn)
  obtain ⟨_,_,_,_,s,l,r,m,d,f,rfl,rfl,rfl⟩ := opt.1
  apply Extraction.result (ps := l) (vs := r) _ m f
  apply d.extract (B := 1) (List.Sublist.refl s) (List.Sublist.refl l) d.row
    (by omega) (by omega)
  intro i _
  exact Nat.mul_le_mul small (show mass s Prod.fst i ≤ s.length from sub.length_le)

theorem vertexBase (opt : Maximum o n p k T) (hn : 0 < n) (hp : 0 < p)
    (lo : 4 ≤ B) (hi : 2*T ≤ B*n) : Result o n p k T B := by
  by_cases small : p ≤ 4
  · exact (smallBudget opt hn hp small).weaken (Nat.le_refl _) (Nat.le_refl _)
      (Nat.mul_le_mul_right _ lo) (by decide)
  have low := opt.2 _ (twinFeasible o n p k (by omega))
  have win : Maximum o n 2 k (2*n) := ⟨twinFeasible o n 2 k (by decide),fun _ h => h.area⟩
  apply (smallBudget win hn (by decide) (by decide)).weaken (by omega) low _ (by decide)
  rw [Nat.mul_left_comm B 2 n]
  omega

/-- Even true maxima can satisfy the second branch across every reduction
in a long interval. The two-row witness works across that entire interval. -/
theorem plateau (hn : 0 < n) (hk : 3 ≤ k) (sparse : 4*(p*p) ≤ n)
    (opt : Maximum false n p k T) (small : Maximum false n q k U)
    (hq : 2 ≤ q) (lt : q*4 < p) :
    4*T < 4*U + T ∧ 4*T ≤ 5*(2*n) ∧ Result false n p k T 5 := by
  have lo := small.2 _ (twinFeasible false n q k hq)
  have hi := (opt.1.col hk).1
  exact ⟨by omega,by omega,vertexBase opt hn (by omega) (by decide) (by omega)⟩
end Bridge.Clean
