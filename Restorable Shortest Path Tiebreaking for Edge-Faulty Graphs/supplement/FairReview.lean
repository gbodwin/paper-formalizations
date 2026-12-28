import FairInputs
namespace IndependentFair
open RestorableShortestPaths Distributed Local Truncated Blocks Discovery Additive FairInputs
variable {n m c D : Nat} {G : Graph (Fin n)} {P : Neighbors n}
  {edge : Fin m → Arc (Fin n)} {S : Finset (Fin n)}

#guard (FairInputs.read (m:=1) (b:=0) (fun _ _ => false) 0).val == 0
#guard (FairInputs.read (m:=1) (b:=4) (fun _ i => i.val == 0 || i.val == 3) 0).val == 9
#guard (FairInputs.read (m:=1) (b:=35) (fun _ _ => true) 0).val == 34359738367

theorem edge_owner (h : Presentation G (List.ofFn edge)) (i : Fin m)
    (w : BitsAt m (drawSize n c)) :
    distribute (ordered edge) (FairInputs.read w) (ordered edge i).1 (ordered edge i).2 =
      Randomized.sampleIndex (w i) :=
  distribute_at (order_presentation h).1 _ i

theorem preserve (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hc : Connected G) (hd : Diameter G D) (hs : 0 < S.card) (c : Nat) :
    Usually n c (fun w : Private₂ n m c S.card =>
      let z := decode₂ w
      let v := PortExecution.outputs₂ P edge c (pipeline n S.card D 2) S z
      Result G S 2 S.card 2 edge₂ (accepted P v)) ∧
    Usually n c (fun w : Private₃ n m c S.card =>
      let z := decode₃ w
      let v := PortExecution.outputs₃ P edge c (pipeline n S.card D 8) S z
      Result G S 3 S.card 8 edge₃ (accepted P v)) := by
  obtain ⟨a,b⟩ := PortExecution.preserver h hp hn hc hd hs c
  unfold Preserved₂ at a
  unfold Preserved₃ at b
  exact ⟨((FairInputs.pull decode₂ bij₂).mpr a).mono (fun _ u => u.2),
    ((FairInputs.pull decode₃ bij₃).mpr b).mono (fun _ u => u.2)⟩

def out₂ (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (D : Nat) (z : Coin n 2 × Random₂ n m c) :=
  PortExecution.outputs₂ P edge (c+2) (pipeline n (quota n 2 c) D 2)
    (Sample.centers z.1) z.2

def out₃ (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (D : Nat) (z : Coin n 8 × Random₃ n m c) :=
  PortExecution.outputs₃ P edge (c+2) (pipeline n (quota n 8 c) D 8)
    (Sample.centers z.1) z.2

def Direct {b : Nat} {X : Type} [Fintype X] (G : Graph (Fin n)) (P : Neighbors n)
    (C : X → Coin n b) (c f K : Nat) (v : X → Notices n) :=
  Usually n (c+1) (fun w =>
    Published G P (Sample.centers (C w)) b c f K (accepted P (v w)) (v w)) ∧
  Expected b c f K (fun w =>
    assembled P (Sample.centers (C w)) f (accepted P (v w)))

theorem via {b f K : Nat} {X Y : Type} [Fintype X] [Fintype Y] {E : Coin n b × Y → Prop}
    (g : X → Coin n b × Y) (hg : Function.Bijective g)
    (v : Coin n b × Y → Notices n)
    (h : Joint G P b c f K (fun z => accepted P (v z)) v E) :
    Direct G P (fun w => (g w).1) c f K (fun w => v (g w)) := by
  refine ⟨((FairInputs.pull g hg).mpr h.1).mono (fun _ u => u.2),?_⟩
  exact (FairInputs.mean (b:=b) (c:=c) g hg f K (fun z =>
    assembled P (Sample.centers z.1) f (accepted P (v z)))).mpr h.2

theorem span (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hd : Diameter G D) (c : Nat) :
    Direct G P (fun w : Public₂ n m c => (choose₂ w).1) c 2 edge₂
      (fun w => out₂ P edge D (choose₂ w)) ∧
    Direct G P (fun w : Public₃ n m c => (choose₃ w).1) c 3 edge₃
      (fun w => out₃ P edge D (choose₃ w)) := by
  obtain ⟨a,b⟩ := PortExecution.spanner h hp hn hd c
  unfold Spanned₂ at a
  unfold Spanned₃ at b
  exact ⟨via (@choose₂ n m c) select₂ (out₂ P edge D) a,
    via (@choose₃ n m c) select₃ (out₃ P edge D) b⟩
#print axioms edge_owner
#print axioms preserve
#print axioms span
end IndependentFair
