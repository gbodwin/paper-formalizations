import AddrReplace
namespace GraphRegularity.Gate.Addr
open Machine Occ.Stack
inductive State where
  | split (n : ℕ) (m : Store) (t : Tr.Config)
  | matchCols (n : ℕ) (m : Store) (g : Grid) (t : Tag.Config)
  | drain (n : ℕ) (m : Store) (g ref mask : Grid)
  | exec (s : S)
  | install (r : Bank) (g : Grid) (v : Replace)
  | done (r : Bank) (g : Grid) (m : Store)

def beginAt (a : Cmd) (t n : ℕ) (m : Store) (g : Grid) :=
  State.exec (.go [a ⋉ base t] (fresh n) ⟨m,g,[]⟩ [])

def tick : State → Option State
  | .split n m t =>
    match t with
    | ⟨.stop,g,[],u⟩ => some (.matchCols n m g (Tag.beginOn u))
    | _ => some (.split n m (Tr.move t))
  | .matchCols n m g t =>
    match t with
    | ⟨.stop,[],ref,mask,[],[]⟩ => some (.drain n m g ref mask)
    | _ => some (.matchCols n m g (Tag.move t))
  | .drain n m (_::g) ref mask => some (.drain n m g ref mask)
  | .drain n m [] (_::ref) mask => some (.drain n m [] ref mask)
  | .drain n m [] [] mask => some (beginAt residuals 5 n m mask)
  | .exec s =>
    match Addr.step s with
    | some t => some (.exec t)
    | none => match s with
      | .go [] r e [] => some (.install (put r .ptr 0) e.grid (.skip (r .ptr) e.mem e.out []))
      | _ => none
  | .install r g v =>
    match replace v with
    | some t => some (.install r g t)
    | none => match v with
      | .done m => some (.done r g m)
      | _ => none
  | .done .. => none

def applyTime (n w t k j : ℕ) :=
  k+baseTime n t+1+(replaceTime w (2+t*n) j+1+1)
theorem installT {n k : ℕ} {a : Cmd} {m d : Store} {g : Grid}
    (h : Runs a k (fresh n) ⟨m,g,[]⟩ [] (fresh n) (store ⟨m,g,[]⟩ d) [])
    (w t j : ℕ) (xs : List ℚ) (u tail : Store) (hl : xs.length = 2+t*n)
    (hm : m = table w xs ++ (u ++ tail)) (hu : u.length = d.length) (hd : d.length = j*(w+1)) :
    Within tick (applyTime n w t k j) (beginAt a t n m g)
      (.done (fresh n) g (table w xs ++ (d ++ tail))) := by
  have b := baseT (loopReady n).toReady t (store ⟨m,g,[]⟩ d) [] 0
  have q : put (fresh n) .ptr 0 = fresh n := Function.update_eq_self _ _
  rw [q,zero_add] at b
  have v := ((h.seq b) []).lift (g := tick) State.exec (by intro i o p; simp only [tick,p])
  have z := (replaceT w xs u d tail hu j hd).lift (g := tick) (.install (fresh n) g)
    (by intro i o p; simp only [tick,p])
  rw [hl] at z
  have start : tick (.exec (.go [] (put (fresh n) .ptr (2+t*n)) (store ⟨m,g,[]⟩ d) [])) =
      some (.install (fresh n) g (.skip (2+t*n) (table w xs ++ (u ++ tail)) d [])) := by
    simp [tick,Addr.step,store,hm,put,show Function.update (fresh n) Reg.ptr 0 = fresh n from q]
  exact v.trans (.cons start (.exactT (z.trans (.cons rfl (.refl _)))))
end GraphRegularity.Gate.Addr
