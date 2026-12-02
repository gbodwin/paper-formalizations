import OnlineReachabilityPreservers.HalfFiveOppositeCycles
import OnlineReachabilityPreservers.AcyclicDetour

/-! A six-cycle of opposite links is impossible when both half-six and full-three bridges are excluded. -/

namespace OnlineReachabilityPreservers

open Finset

local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [LinearOrder I] [DecidableEq V]

private structure OppositeSixCycle (paths : I → List V) where
  vertex : Fin 6 → V
  injective : Function.Injective vertex
  forward : Fin 6 → I
  backward : Fin 6 → I
  link : ∀ i, OppositeNeighbors paths (forward i) (backward i) (vertex i) (vertex (i+1))

private theorem oppositeSix_add_two (i : Fin 6) : (i+1)+1=i+2 :=
  (by decide : ∀ i : Fin 6, (i+1)+1=i+2) i

private abbrev oppositeSixOwner {paths : I → List V} (c : OppositeSixCycle paths) (row : I) (i : Fin 6) : Prop :=
  row=c.forward i ∨ row=c.backward i

private theorem oppositeSixOwner_of_mem {paths : I → List V} (c : OppositeSixCycle paths)
    (three : BridgeFree (Before paths) 3) {row : I} {i : Fin 6}
    (first : c.vertex i∈paths row) (last : c.vertex (i+1)∈paths row) : oppositeSixOwner c row i := by
  have different : i≠i+1 := (by decide : ∀ i : Fin 6, i≠i+1) i
  rcases listBefore_total first last (c.injective.ne different) with along | against
  · left
    by_contra mismatch
    exact no_parallel_list_steps three.halfFree (by decide) mismatch along (c.link i).2.1
  · right
    by_contra mismatch
    exact no_parallel_list_steps three.halfFree (by decide) mismatch against (c.link i).2.2.1

omit [LinearOrder I] in
private theorem oppositeSixOwner_mem {paths : I → List V} (c : OppositeSixCycle paths) {row : I} {i : Fin 6}
    (owner : oppositeSixOwner c row i) : c.vertex i∈paths row ∧ c.vertex (i+1)∈paths row := by
  rcases owner with same | same
  · rw [same]
    exact ⟨(c.link i).2.1.1,(c.link i).2.1.2.1⟩
  · rw [same]
    exact ⟨(c.link i).2.2.1.2.1,(c.link i).2.2.1.1⟩

private theorem oppositeSix_forward_ne_next_backward {paths : I → List V} (c : OppositeSixCycle paths)
    (three : BridgeFree (Before paths) 3) (i : Fin 6) : c.forward i≠c.backward (i+1) := by
  intro same
  have next := oppositeNeighbors_swap three (c.link (i+1))
  rw [← same] at next
  have equal := c.injective (oppositeNeighbors_in_unique three (c.link i) next)
  exact (by decide : ∀ i : Fin 6, i≠(i+1)+1) i equal

private theorem oppositeSix_backward_ne_next_forward {paths : I → List V} (c : OppositeSixCycle paths)
    (three : BridgeFree (Before paths) 3) (i : Fin 6) : c.backward i≠c.forward (i+1) := by
  intro same
  have prev := oppositeNeighbors_swap three (c.link i)
  rw [same] at prev
  have equal := c.injective (oppositeNeighbors_out_unique three prev (c.link (i+1)))
  exact (by decide : ∀ i : Fin 6, i≠(i+1)+1) i equal

private theorem oppositeSix_prop_of_succ {P : Fin 6 → Prop} (first : P 0)
    (extend : ∀ i, P i → P (i+1)) (i : Fin 6) : P i := by
  fin_cases i
  · exact first
  · exact extend 0 first
  · exact extend 1 (extend 0 first)
  · exact extend 2 (extend 1 (extend 0 first))
  · exact extend 3 (extend 2 (extend 1 (extend 0 first)))
  · exact extend 4 (extend 3 (extend 2 (extend 1 (extend 0 first))))

private theorem oppositeSix_no_spanning {paths : I → List V} (c : OppositeSixCycle paths)
    (three : BridgeFree (Before paths) 3) (row : I) (spanning : ∀ i, c.vertex i∈paths row) : False := by
  have owns (i : Fin 6) : oppositeSixOwner c row i :=
    oppositeSixOwner_of_mem c three (spanning i) (spanning (i+1))
  rcases owns 0 with first | first
  · have same (i : Fin 6) : row=c.forward i :=
      oppositeSix_prop_of_succ (P := fun j => row=c.forward j) first (fun i h => (owns (i+1)).resolve_right
        (fun wrong => oppositeSix_forward_ne_next_backward c three i (h.symm.trans wrong))) i
    have step (i : Fin 6) : (paths row).idxOf (c.vertex i)<(paths row).idxOf (c.vertex (i+1)) :=
      (same i).symm ▸ (c.link i).2.1.2.2
    exact (lt_irrefl _) ((step 0).trans ((step 1).trans ((step 2).trans ((step 3).trans ((step 4).trans (step 5))))))
  · have same (i : Fin 6) : row=c.backward i :=
      oppositeSix_prop_of_succ (P := fun j => row=c.backward j) first (fun i h => (owns (i+1)).resolve_left
        (fun wrong => oppositeSix_backward_ne_next_forward c three i (h.symm.trans wrong))) i
    have step (i : Fin 6) : (paths row).idxOf (c.vertex (i+1))<(paths row).idxOf (c.vertex i) :=
      (same i).symm ▸ (c.link i).2.2.1.2.2
    exact (lt_irrefl _) ((step 5).trans ((step 4).trans ((step 3).trans ((step 2).trans ((step 1).trans (step 0))))))

private theorem oppositeSix_middle {paths : I → List V} (c : OppositeSixCycle paths)
    (three : BridgeFree (Before paths) 3) {row : I} (i : Fin 6)
    (first : c.vertex i∈paths row) (last : c.vertex ((i+1)+1)∈paths row) : c.vertex (i+1)∈paths row := by
  have different := (by decide : ∀ i : Fin 6, i≠(i+1)+1) i
  exact halfThree_middle_on_line three.halfFree first last (c.injective.ne different)
    ⟨_,_,c.link i⟩ ⟨_,_,c.link (i+1)⟩

private theorem oppositeSix_no_opposed_owners {paths : I → List V} (c : OppositeSixCycle paths)
    (three : BridgeFree (Before paths) 3) {row : I} (i : Fin 6)
    (first : oppositeSixOwner c row i) (second : oppositeSixOwner c row (i+3)) : False := by
  obtain ⟨zero,one⟩ := oppositeSixOwner_mem c first
  obtain ⟨threeIn,four⟩ := oppositeSixOwner_mem c second
  have firstShift := (by decide : ∀ i : Fin 6, ((i+1)+1)+1=i+3) i
  have two : c.vertex (i+2)∈paths row := by
    have next := oppositeSix_middle c three (i+1) one (by simpa only [firstShift] using threeIn)
    simpa only [oppositeSix_add_two] using next
  have fourShift := (by decide : ∀ i : Fin 6, (i+3)+1=i+4) i
  have fourIn : c.vertex (i+4)∈paths row := by simpa only [fourShift] using four
  have five : c.vertex (i+5)∈paths row := by
    have wrap := (by decide : ∀ i : Fin 6, ((i+4)+1)+1=i) i
    have step := (by decide : ∀ i : Fin 6, (i+4)+1=i+5) i
    have zeroIn : c.vertex (((i+4)+1)+1)∈paths row := by simpa only [wrap] using zero
    have next := oppositeSix_middle c three (i+4) fourIn zeroIn
    simpa only [step] using next
  apply oppositeSix_no_spanning c three row
  have every (j : Fin 6) : c.vertex (i+j)∈paths row := by
    fin_cases j
    · change c.vertex (i+0)∈paths row
      simpa only [add_zero] using zero
    · exact one
    · exact two
    · exact threeIn
    · exact fourIn
    · exact five
  intro j
  simpa only [add_comm i,sub_add_cancel] using every (j-i)

private theorem oppositeSix_inner_owner {paths : I → List V} (c : OppositeSixCycle paths)
    (three : BridgeFree (Before paths) 3) {row : I} (i : Fin 6)
    (left : oppositeSixOwner c row i) (right : oppositeSixOwner c row ((i+1)+1)) : oppositeSixOwner c row (i+1) :=
  oppositeSixOwner_of_mem c three (oppositeSixOwner_mem c left).2 (oppositeSixOwner_mem c right).1

private theorem oppositeSix_forward_middle {paths : I → List V} (c : OppositeSixCycle paths)
    (three : BridgeFree (Before paths) 3) (i : Fin 6) (same : c.forward i=c.forward (i+2)) :
    c.forward i=c.forward (i+1) :=
  (oppositeSix_inner_owner c three i (Or.inl rfl) (Or.inl (by simpa only [oppositeSix_add_two] using same))).resolve_right
    (oppositeSix_forward_ne_next_backward c three i)

private theorem oppositeSix_backward_middle {paths : I → List V} (c : OppositeSixCycle paths)
    (three : BridgeFree (Before paths) 3) (i : Fin 6) (same : c.backward i=c.backward (i+2)) :
    c.backward i=c.backward (i+1) :=
  (oppositeSix_inner_owner c three i (Or.inr rfl) (Or.inr (by simpa only [oppositeSix_add_two] using same))).resolve_left
    (oppositeSix_backward_ne_next_forward c three i)

private theorem oppositeSix_no_forward_mid_backward {paths : I → List V} (c : OppositeSixCycle paths)
    (three : BridgeFree (Before paths) 3) (i : Fin 6) : c.forward i≠c.backward (i+2) := by
  intro same
  have mid := oppositeSix_inner_owner c three i (Or.inl rfl) (Or.inr (by simpa only [oppositeSix_add_two] using same))
  rcases mid with forward | backward
  · exact oppositeSix_forward_ne_next_backward c three (i+1) (by simpa only [oppositeSix_add_two] using forward.symm.trans same)
  · exact oppositeSix_forward_ne_next_backward c three i backward

private theorem oppositeSix_no_backward_mid_forward {paths : I → List V} (c : OppositeSixCycle paths)
    (three : BridgeFree (Before paths) 3) (i : Fin 6) : c.backward i≠c.forward (i+2) := by
  intro same
  have mid := oppositeSix_inner_owner c three i (Or.inr rfl) (Or.inl (by simpa only [oppositeSix_add_two] using same))
  rcases mid with forward | backward
  · exact oppositeSix_backward_ne_next_forward c three i forward
  · exact oppositeSix_backward_ne_next_forward c three (i+1) (by simpa only [oppositeSix_add_two] using backward.symm.trans same)

private theorem oppositeSix_forward_ne_backward {paths : I → List V} (c : OppositeSixCycle paths)
    (three : BridgeFree (Before paths) 3) (i j : Fin 6) : c.forward i≠c.backward j := by
  have different (d : Fin 6) : c.forward i≠c.backward (i+d) := by
    fin_cases d
    · change c.forward i≠c.backward (i+0)
      simpa only [add_zero] using (c.link i).1
    · exact oppositeSix_forward_ne_next_backward c three i
    · exact oppositeSix_no_forward_mid_backward c three i
    · intro same
      exact oppositeSix_no_opposed_owners c three i (Or.inl rfl) (Or.inr same)
    · have wrap : (i+4)+2=i := by simp only [add_assoc,show (4+2 : Fin 6)=0 from rfl,add_zero]
      have h := oppositeSix_no_backward_mid_forward c three (i+4)
      rw [wrap] at h
      exact h.symm
    · have wrap : (i+5)+1=i := by simp only [add_assoc,show (5+1 : Fin 6)=0 from rfl,add_zero]
      have h := oppositeSix_backward_ne_next_forward c three (i+5)
      rw [wrap] at h
      exact h.symm
  simpa only [add_comm i,sub_add_cancel] using different (j-i)

private def oppositeSixCenter (lane : Fin 6 → I) (i : Fin 6) : Prop :=
  lane (i+5)=lane i ∧ lane i=lane (i+1)

omit [LinearOrder I] in
private theorem oppositeSix_centers_separated (lane : Fin 6 → I)
    (far : ∀ i, lane i≠lane (i+3)) (i : Fin 6) (center : oppositeSixCenter lane i) :
    ¬ oppositeSixCenter lane (i+1) ∧ ¬ oppositeSixCenter lane (i+2) := by
  have apart := far (i+5)
  rw [(by decide : ∀ i : Fin 6, (i+5)+3=i+2) i] at apart
  constructor
  · intro next
    have join := next.2
    rw [oppositeSix_add_two] at join
    exact apart (center.1.trans (center.2.trans join))
  · intro later
    have join := later.1
    rw [(by decide : ∀ i : Fin 6, (i+2)+5=i+1) i] at join
    exact apart (center.1.trans (center.2.trans join))

omit [LinearOrder I] in
private theorem oppositeSix_choose_vertex (forward backward : Fin 6 → I)
    (forwardFar : ∀ i, forward i≠forward (i+3)) (backwardFar : ∀ i, backward i≠backward (i+3)) :
    ∃ i, ¬oppositeSixCenter forward i ∧ ¬oppositeSixCenter backward (i+5) := by
  by_contra! blocked
  have atZero : oppositeSixCenter forward 0 ∨ oppositeSixCenter backward 5 :=
    (em (oppositeSixCenter forward 0)).imp id (blocked 0)
  have atOne : oppositeSixCenter forward 1 ∨ oppositeSixCenter backward 0 :=
    (em (oppositeSixCenter forward 1)).imp id (blocked 1)
  have atTwo : oppositeSixCenter forward 2 ∨ oppositeSixCenter backward 1 :=
    (em (oppositeSixCenter forward 2)).imp id (blocked 2)
  let forwardApart := oppositeSix_centers_separated forward forwardFar
  let backwardApart := oppositeSix_centers_separated backward backwardFar
  rcases atZero with f0|b5 <;> rcases atOne with f1|b0 <;> rcases atTwo with f2|b1
  all_goals first
    | exact (forwardApart 0 f0).1 f1
    | exact (forwardApart 0 f0).2 f2
    | exact (forwardApart 1 f1).1 f2
    | exact (backwardApart 5 b5).1 b0
    | exact (backwardApart 5 b5).2 b1
    | exact (backwardApart 0 b0).1 b1

private def oppositeSixOffset (i : ℕ) : Fin 6 := ⟨i%6,Nat.mod_lt _ (by decide)⟩

private theorem oppositeSixOffset_add (a b : ℕ) : oppositeSixOffset (a+b)=oppositeSixOffset a+oppositeSixOffset b := by
  apply Fin.ext
  change (a+b)%6=(a%6+b%6)%6
  exact Nat.add_mod a b 6

private theorem oppositeSix_arrival {paths : I → List V} (c : OppositeSixCycle paths)
    (three : BridgeFree (Before paths) 3) (six : HalfBridgeFree (Before paths) 6) (i : Fin 6)
    (openGap : ¬oppositeSixCenter c.forward i) : c.backward i<c.forward (i+5) := by
  let index (j : ℕ) := i+oppositeSixOffset (j+1)
  let corners (j : ℕ) := c.vertex (index j)
  let rows (j : ℕ) := c.forward (index j)
  have indexAdd (j d : ℕ) : index (j+d)=index j+oppositeSixOffset d := by
    unfold index
    rw [show j+d+1=j+1+d by omega,oppositeSixOffset_add,add_assoc]
  have step (j : ℕ) : Before paths (rows j) (corners j) (corners (j+1)) := by
    change Before paths (c.forward (index j)) (c.vertex (index j)) (c.vertex (index (j+1)))
    rw [indexAdd j 1]
    exact (c.link (index j)).2.1
  have different (j : ℕ) (jIn : j≤5) (k : ℕ) (kIn : k≤5) (same : corners j=corners k) : j=k := by
    have values := congrArg Fin.val (add_left_cancel (c.injective same))
    change (j+1)%6=(k+1)%6 at values
    omega
  have river : Before paths (c.backward i) (corners 0) (corners 5) := by
    change Before paths (c.backward i) (c.vertex (i+1)) (c.vertex (i+0))
    rw [add_zero]
    exact (c.link i).2.2.1
  have shortcut (j k : ℕ) (within : j≤k) (last : k<5) (same : rows j=rows k) :
      Before paths (rows j) (corners j) (corners (k+1)) := by
    have gap : k≤j+2 := by
      by_contra! longer
      rcases (show k=j+3 ∨ (j=0 ∧ k=4) by omega) with followed | ⟨first,last⟩
      · subst k
        change c.forward (index j)=c.forward (index (j+3)) at same
        rw [indexAdd j 3] at same
        exact oppositeSix_no_opposed_owners c three (index j) (Or.inl rfl) (Or.inl same)
      · subst j k
        have endpoints : c.forward (i+1)=c.forward (i+5) := same
        have wrap := (by decide : ∀ i : Fin 6, (i+5)+2=i+1) i
        have middle := oppositeSix_forward_middle c three (i+5) (by simpa only [wrap] using endpoints.symm)
        rw [(by decide : ∀ i : Fin 6, (i+5)+1=i) i] at middle
        exact openGap ⟨middle,middle.symm.trans endpoints.symm⟩
    rcases (show k=j ∨ k=j+1 ∨ k=j+2 by omega) with equal | next | after
    · subst k
      exact step j
    · subst k
      have left := step j
      have right : Before paths (rows j) (corners (j+1)) (corners (j+1+1)) := same.symm ▸ step (j+1)
      exact ⟨left.1,right.2.1,left.2.2.trans right.2.2⟩
    · subst k
      have middleSame : rows j=rows (j+1) := by
        change c.forward (index j)=c.forward (index (j+1))
        rw [indexAdd j 1]
        exact oppositeSix_forward_middle c three (index j)
          (by simpa only [rows,indexAdd j 2,show oppositeSixOffset 2=(2 : Fin 6) from rfl] using same)
      have left := step j
      have middle : Before paths (rows j) (corners (j+1)) (corners (j+2)) := middleSame.symm ▸ step (j+1)
      have right : Before paths (rows j) (corners (j+2)) (corners (j+2+1)) := same.symm ▸ step (j+2)
      exact ⟨left.1,right.2.1,left.2.2.trans (middle.2.2.trans right.2.2)⟩
  obtain ⟨length,bound,bridge,riverEq,lastEq⟩ := bridge_from_forward_repetitions (Before paths) corners rows
    (c.backward i) 5 (by decide) different river
    (fun j _ => (oppositeSix_forward_ne_backward c three (index j) i).symm) shortcut
  have arrival := six (k := length) (by omega) bridge
  rw [riverEq,lastEq] at arrival
  change ¬c.forward (i+5)<c.backward i at arrival
  exact (le_of_not_gt arrival).lt_of_ne (oppositeSix_forward_ne_backward c three (i+5) i).symm

private def oppositeSixReverse {paths : I → List V} (c : OppositeSixCycle paths)
    (three : BridgeFree (Before paths) 3) : OppositeSixCycle paths where
  vertex i := c.vertex (-i)
  injective := fun _ _ same => neg_injective (c.injective same)
  forward i := c.backward (-i+5)
  backward i := c.forward (-i+5)
  link i := by
    have first := (by decide : ∀ i : Fin 6, (-i+5)+1= -i) i
    have last := (by decide : ∀ i : Fin 6, -i+5= -(i+1)) i
    change OppositeNeighbors paths (c.backward (-i+5)) (c.forward (-i+5)) (c.vertex (-i)) (c.vertex (-(i+1)))
    rw [← last]
    simpa only [first] using oppositeNeighbors_swap three (c.link (-i+5))

/-- Excluding half bridges through six and full bridges through three forbids any six-cycle of opposite links. -/
theorem halfSixFullThree_oppositeLinkGraph_no_hexagon {paths : I → List V}
    (three : BridgeFree (Before paths) 3) (six : HalfBridgeFree (Before paths) 6)
    (vertex : Fin 6 → V) (injective : Function.Injective vertex)
    (side : ∀ i, (oppositeLinkGraph paths three).Adj (vertex i) (vertex (i+1))) : False := by
  classical
  have owners (i : Fin 6) : ∃ a b, OppositeNeighbors paths a b (vertex i) (vertex (i+1)) := side i
  choose forward backward link using owners
  let c : OppositeSixCycle paths := ⟨vertex,injective,forward,backward,link⟩
  have forwardFar (i : Fin 6) : c.forward i≠c.forward (i+3) :=
    fun same => oppositeSix_no_opposed_owners c three i (Or.inl rfl) (Or.inl same)
  have backwardFar (i : Fin 6) : c.backward i≠c.backward (i+3) :=
    fun same => oppositeSix_no_opposed_owners c three i (Or.inr rfl) (Or.inr same)
  obtain ⟨i,gap,backGap⟩ := oppositeSix_choose_vertex c.forward c.backward forwardFar backwardFar
  have along := oppositeSix_arrival c three six i gap
  let reversed := oppositeSixReverse c three
  have invPrev := (by decide : ∀ i : Fin 6, -(-i+5)+5=i) i
  have invMid := (by decide : ∀ i : Fin 6, -(-i)+5=i+5) i
  have invNext := (by decide : ∀ i : Fin 6, -(-i+1)+5=(i+5)+5) i
  have close := (by decide : ∀ i : Fin 6, (i+5)+1=i) i
  have revGap : ¬oppositeSixCenter reversed.forward (-i) := by
    intro closed
    change c.backward (-(-i+5)+5)=c.backward (-(-i)+5) ∧
      c.backward (-(-i)+5)=c.backward (-(-i+1)+5) at closed
    rw [invPrev,invMid,invNext] at closed
    exact backGap ⟨closed.2.symm,by rw [close]; exact closed.1.symm⟩
  have against := oppositeSix_arrival reversed three six (-i) revGap
  change c.forward (-(-i)+5)<c.backward (-(-i+5)+5) at against
  rw [invMid,invPrev] at against
  exact against.not_ge along.le

/-- Under the same exclusions, every cycle of consecutive opposite links has length at least seven. -/
theorem halfSixFullThree_oppositeLinkGraph_cycle_length_gt_six {paths : I → List V}
    (three : BridgeFree (Before paths) 3) (six : HalfBridgeFree (Before paths) 6) {u : V}
    (cycle : (oppositeLinkGraph paths three).Walk u u) (simple : cycle.IsCycle) : 6<cycle.length := by
  by_contra! short
  have five : HalfBridgeFree (Before paths) 5 := fun _ size => six (size.trans (by decide))
  have longer : 5<cycle.length := halfFive_oppositeLinkGraph_cycle_length_gt_five five cycle simple
  have length : cycle.length=6 := by omega
  let vertex (i : Fin 6) := cycle.getVert i.val
  have injective : Function.Injective vertex := by
    intro i j same
    apply Fin.ext
    exact simple.getVert_injOn' (show i.val≤cycle.length-1 by have := i.isLt; omega)
      (show j.val≤cycle.length-1 by have := j.isLt; omega) same
  have side (i : ℕ) (inside : i<6) : (oppositeLinkGraph paths three).Adj (cycle.getVert i) (cycle.getVert (i+1)) :=
    cycle.adj_getVert_succ (inside.trans_le length.symm.le)
  have closes : cycle.getVert 6=cycle.getVert 0 := by
    calc
      _ = cycle.getVert cycle.length := congrArg cycle.getVert length.symm
      _ = _ := by simp [SimpleGraph.Walk.getVert_length]
  apply halfSixFullThree_oppositeLinkGraph_no_hexagon three six vertex injective
  intro i
  fin_cases i
  · exact side 0 (by decide)
  · exact side 1 (by decide)
  · exact side 2 (by decide)
  · exact side 3 (by decide)
  · exact side 4 (by decide)
  · change (oppositeLinkGraph paths three).Adj (cycle.getVert 5) (cycle.getVert 0)
    rw [← closes]
    exact side 5 (by decide)

/-- A surviving opposite six-cycle in a half-six-free family forces a full three-bridge. -/
theorem halfSix_opposite_hexagon_forces_full_three {paths : I → List V}
    (six : HalfBridgeFree (Before paths) 6) (vertex : Fin 6 → V) (injective : Function.Injective vertex)
    (side : ∀ i, (oppositeLinkGraphOfHalfTwo paths (fun _ h => six (h.trans (by decide)))).Adj
      (vertex i) (vertex (i+1))) : Nonempty (Bridge (Before paths) 1) := by
  by_contra missing
  have three : BridgeFree (Before paths) 3 := by
    intro k size
    refine ⟨fun bridge => ?_⟩
    rcases (show k=0 ∨ k=1 by omega) with zero | one
    · subst k
      exact no_parallel_list_steps six (by decide) (bridge.river_ne_arc 0) bridge.riverStep (bridge.arcStep 0)
    · subst k
      exact missing ⟨bridge⟩
  exact halfSixFullThree_oppositeLinkGraph_no_hexagon three six vertex injective side

end OnlineReachabilityPreservers
