import PartService
namespace GraphRegularity.Gate.Trial.Partition.Linear
open Machine Addr Cost PositiveSelector NotesBridge SelectorRun Batch
variable {n b s U : ℕ} {A : QMat n} {d : Fin n → ℕ} {L : DenseOptimizer n}
inductive Flow (α : Type) where
  | init (f : Batch.Frame)
  | build (w t count : ℕ) (a : Rows) (p : Pack.State)
  | send (f : Batch.Frame) (p : Store)
  | busy (f : Batch.Frame) (s : α)
  | drain (f : Batch.Frame) (p : Store) (o : Option Store)
  | extract (f : Batch.Frame) (p : Level.Reply.State)
  | erase (f : Batch.Frame) (m : Store) (r : Rows)
  | push (f : Batch.Frame) (r : Rows)
def worker (F : Solver) : Worker (Flow F.S) where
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
    | .send f p => some (.run (.busy {f with calls:=f.calls+1} (F.start p)))
    | .busy f x =>
      match F.step x with
      | some y => some (.run (.busy f y))
      | none => match F.out x with
        | none => none
        | some (p,z) => some (.run (.drain f p z))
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
variable (F : Solver) (f : Batch.Frame)
theorem drain (p : Store) (o : Option Store) :
    Within (Batch.next (worker F)) (p.length+1) (.run (.drain f p o))
      (.run (.extract {f with twice:=0} (.input f.twice o))) := by
  induction p with
  | nil => exact .one rfl
  | cons _ _ ih => exact .cons rfl ih
theorem erase (m : Store) (r : Rows) :
    Within (Batch.next (worker F)) (m.length+1) (.run (.erase f m r)) (.run (.push f r)) := by
  induction m with
  | nil => exact .one rfl
  | cons _ _ ih => exact .cons rfl ih
theorem push (r : Rows) :
    Within (Batch.next (worker F)) (r.length+1) (.run (.push f r)) (.done {f with out:=r.reverse ++ f.out}) := by
  induction r generalizing f with
  | nil => exact .one rfl
  | cons v r ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)

end GraphRegularity.Gate.Trial.Partition.Linear
