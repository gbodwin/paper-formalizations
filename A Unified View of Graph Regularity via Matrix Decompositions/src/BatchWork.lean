import BatchLoop
namespace GraphRegularity.Gate.Batch
open Machine PositiveSelector NotesBridge SelectorRun
variable {n b s : ℕ} {A : QMat n} {d : Fin n → ℕ} {F : Pack.Port} {L : DenseOptimizer n}
inductive Job where
  | init (f : Frame)
  | build (w t count : ℕ) (a : Rows) (p : Pack.State)
  | send (f : Frame) (p : Store)
  | drain (f : Frame) (p : Store) (o : Option Store)
  | extract (f : Frame) (p : Level.Reply.State)
  | erase (f : Frame) (m : Store) (r : Rows)
  | push (f : Frame) (r : Rows)
def job (F : Pack.Port) : Worker Job where
  start := .init
  tick
    | .init f => match f.pos with
      | [j,i,y,x] => some (.run (.build f.w f.twice f.calls f.out (Pack.start f.n i j (x+1) (y+1) f.m f.grid)))
      | _ => none
    | .build w t h a p =>
      match Pack.step p with
      | some r => some (.run (.build w t h a r))
      | none => match p with
        | .done n i j (x+1) (y+1) m g b =>
          some (.run (.send ⟨n,w,t,m,g,[j,i,y,x],a,h⟩ b))
        | _ => none
    | .send f p => some (.run (.drain {f with calls:=f.calls+1} p (F p)))
    | .drain f (_::p) o => some (.run (.drain f p o))
    | .drain f [] o => some (.run (.extract {f with twice:=0} (.input f.twice o)))
    | .extract f p =>
      match Level.Reply.step p with
      | some r => some (.run (.extract f r))
      | none => match p with
        | .done t o r => some (.run (.erase {f with twice:=t} (o.getD []) r))
        | _ => none
    | .erase f (_::m) r => some (.run (.erase f m r))
    | .erase f [] r => some (.run (.push f r))
    | .push f (v::r) => some (.run (.push {f with out:=v::f.out} r))
    | .push f [] => some (.done f)
variable (F : Pack.Port) (f : Frame)
theorem drain (p : Store) (o : Option Store) :
    Within (next (job F)) (p.length+1) (.run (.drain f p o))
      (.run (.extract {f with twice:=0} (.input f.twice o))) := by
  induction p with
  | nil => exact .one rfl
  | cons _ _ ih => exact .cons rfl ih
theorem erase (m : Store) (r : Rows) :
    Within (next (job F)) (m.length+1) (.run (.erase f m r)) (.run (.push f r)) := by
  induction m with
  | nil => exact .one rfl
  | cons _ _ ih => exact .cons rfl ih
theorem push (r : Rows) :
    Within (next (job F)) (r.length+1) (.run (.push f r)) (.done {f with out:=r.reverse ++ f.out}) := by
  induction r generalizing f with
  | nil => exact .one rfl
  | cons v r ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
def packet (n w : ℕ) :=
  ((4*n+3*n^2+4)*(2*n+n^2+1)+(2*n+n^2))*(w+1)
theorem packetSize (g : Guess n) (A : QMat n) (d : Fin n → ℕ) (w : ℕ) :
    (Pack.payload w A d g).length = packet n w := by
  have h (l : List (LP.Row n)) :
      (l.flatMap (Pack.line d g)).length = l.length*((coordinates n).length+1) := by
    induction l with
    | nil => simp
    | cons _ _ ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,add_comm]
      simp [Pack.line]
  have eq : Pack.flatten (Pack.dense A d g) = (constraints n).flatMap (Pack.line d g) ++
      (coordinates n).map (LP.obj A) := by
    rw [Pack.layout,Pack.ordering]
    simp only [List.flatMap_append,List.append_assoc]
  rw [Pack.payload,table_length,eq,List.length_append,h,List.length_map,
    (SelectorRun.dimensions n).1,(SelectorRun.dimensions n).2]
  rfl
end GraphRegularity.Gate.Batch
