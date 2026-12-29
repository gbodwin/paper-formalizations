import KeyPacket
namespace GraphRegularity.Gate.Blocks.Strong
open Machine Addr Occ.Word
inductive State (α : Type) where
  | copy (a : ℕ) (m : Store) (s : Copy.State (Option Bool))
  | matrix (p : Rows) (s : Addr.State)
  | batch (g : Rows) (s : Stream.State α)
  | add (g p : Rows) (a : Bank) (c : Rows) (s : Sum.State)
  | done (g p : Rows) (a : Bank) (c : Rows) (m : Store) (r : Bank) (v t : Store)
variable {α : Type} (o : Weak.Port α)
def step : State α → Option (State α)
  | .copy n m s =>
    match Copy.step s with
    | some x => some (.copy n m x)
    | none => match s with
      | .done p r => some (.matrix p (initial n m r))
      | _ => none
  | .matrix p s =>
    match Addr.tick s with
    | some x => some (.matrix p x)
    | none => match s with
      | .done a g m => some (.batch g (.list a m (Blocks.begin p)))
      | _ => none
  | .batch g s =>
    match Stream.step o s with
    | some x => some (.batch g x)
    | none => match s with
      | .done p ⟨a,m,[]⟩ c t => some (.add g p a c (.count m t [] 0))
      | _ => none
  | .add g p a c s =>
    match Sum.step s with
    | some x => some (.add g p a c x)
    | none => match s with
      | .run m (.go [] r ⟨v,[],t⟩ []) => some (.done g p a c m r v t)
      | _ => none
  | _ => none
def duration (n k b U : ℕ) :=
  Copy.time (k*(n+1)) + (matrixBill n (nextWidth n b)+1) +
    (Stream.duration n k (nextWidth n b) U+1) + (Sum.time n (k*k) (nextWidth n b)+1) + 1

variable {n b U : ℕ} {A : MatrixQ n} {δ : ℚ} {q : OracleQ n}
def start (n : ℕ) (m : Store) (p : Rows) : State α := .copy n m (.flip p [] [])

theorem run [NeZero n] (ho : Weak.Interface o q b U) (h : WL.Sized b A)
    (hp : Cost.Bits b (δ:ℝ)) (P : Occ.Part (Fin n)) :
    let w := Weak.width n b
    let p := Occ.Stack.encodePart P
    let c := RR.config q U true A δ
    let v := Packet.vec P q (Packet.R P A δ)
    (Trace.advance (step o))^[duration n P.k b U]
      (start n (memory w (weighted A δ)) p) =
      .done (eqGrid P) p (fresh n) (Occ.Stack.extra c P)
        (memory w (matrixData (weighted A δ) P)) (fresh (P.k*P.k))
        (Sum.input w v).mem (record w (Occ.tick c P).score) := by
  intro w p c v
  let d := weighted A δ
  let D := matrixData d P
  let M := Packet.R P A δ
  have he : D.M = M := Weak.matrix_eq A δ P
  have hr : WL.Sized (blockWidth n b) D.M := he.symm ▸ blockBits P h hp
  have x := (Copy.clone p).lift (g := step o) (.copy n (memory w d))
    (by intro i j e; simp only [step,e])
  rw [Occ.Stack.initLength] at x
  have y := (matrixTapes (d := d) (h.mono (Weak.roomInput n b))
    ((nodeBits h hp).mono (Weak.roomNode n b)) P).lift (g := step o) (.matrix p)
    (by intro i j e; simp only [step,e])
  have z := (Stream.ordered P ho (Weak.room n b) (d := D) hr).lift
    (g := step o) (.batch (eqGrid P)) (by intro i j e; simp only [step,e])
  rw [he,Packet.masks P q A δ U,Packet.data] at z
  have t := (Sum.aggregate D v (Packet.size P q M (blockBits P h hp)) (Packet.count P)).lift
    (g := step o) (.add (eqGrid P) p (fresh n) (Occ.Stack.extra c P))
    (by intro i j e; simp only [step,e])
  rw [show (∑ i, v i) = (Occ.tick c P).score from Packet.score P q A δ U] at t
  rw [← List.append_nil (record w (Occ.tick c P).score)]
  exact (((((Within.exactT x).trans (.cons rfl y)).trans (.cons rfl z)).trans
    (.cons rfl t)).trans (.one rfl)).run rfl
end GraphRegularity.Gate.Blocks.Strong
