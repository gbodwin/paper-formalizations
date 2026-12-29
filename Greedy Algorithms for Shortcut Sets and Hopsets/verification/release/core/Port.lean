import MachineOutput
namespace ShortcutRAM.Fast
open GreedyShortcuts Pre Cache E Cmd Queue ShortcutRAM.Dense
variable {c : Config} {m t u : Mem} {d i j k a l b : ℕ} {xs ys : List Pair} {x : Pair}

open PathBlocks PathFour
open PathOutput (count_le_size)

/-- Only stores of the literal 1 are permitted at the observed bank. -/
def writesOnes : Cmd → Bool
  | .store b _ x => if b%256=13 then match x with
    | .lit 1 => true
    | _ => false
    else true
  | .seq p q => writesOnes p && writesOnes q
  | .guard _ p | .loop _ _ _ p => writesOnes p

/-- External port stores the most recently emitted word first. -/
structure Port where
  ram : Mem
  out : List ℕ
  cost : ℕ

def observe (c : Config) (b i : ℕ) (m : Mem) (out : List ℕ) :=
  if b%256=13 ∧ i<c.n*c.n ∧ rd m 13 i=0 then i::out else out

def iter (c : Config) (r : ℕ) (body : Mem → List ℕ → Port)
    (m : Mem) (out : List ℕ) : ℕ → Port
  | 0 => ⟨m,out,1⟩
  | j+1 =>
    let z := iter c r body m out j
    let v := body (wr c z.ram 0 r j) z.out
    ⟨v.ram,v.out,z.cost+v.cost+8⟩

def execute (c : Config) : Cmd → Mem → List ℕ → Port
  | .store b i x,m,out =>
    let a := i.eval c m
    ⟨wr c m b a (x.eval c m),observe c b a m out,i.work+x.work+4+32⟩
  | .seq p q,m,out =>
    let u := execute c p m out
    let v := execute c q u.ram u.out
    ⟨v.ram,v.out,u.cost+v.cost+1⟩
  | .guard e p,m,out =>
    if e.eval c m=0 then ⟨m,out,e.work+2⟩ else
    let v := execute c p m out
    ⟨v.ram,v.out,e.work+2+v.cost⟩
  | .loop r f e p,m,out =>
    let v := iter c r (execute c p) m out (min (f*(c.n+1)) (e.eval c m))
    ⟨v.ram,v.out,e.work+6+v.cost⟩

structure Tracks (c : Config) (m : Mem) (out : List ℕ) : Prop where
  unique : out.Nodup
  mem : ∀ j, j ∈ out ↔ j < c.n*c.n ∧ rd m 13 j ≠ 0

variable {out : List ℕ}

theorem Tracks.other (h : Tracks c m out) (ne : b%256≠13) (i x : ℕ) :
    Tracks c (wr c m b i x) out := by
  refine ⟨h.unique,fun j => ?_⟩
  rw [read_other (show b%256 ≠ 13%256 from ne),h.mem]

theorem Tracks.write (h : Tracks c m out) (b : ℕ) (i x : E)
    (ok : writesOnes (.store b i x)) :
    Tracks c (wr c m b (i.eval c m) (x.eval c m)) (observe c b (i.eval c m) m out) := by
  by_cases hb : b%256 = 13
  case neg => simpa [observe,hb] using h.other hb (i.eval c m) (x.eval c m)
  have one : x = .lit 1 := by
    simp only [writesOnes,hb,ite_true] at ok
    split at ok
    · rfl
    contradiction
  subst x
  have addr : word c (i.eval c m) = i.eval c m := by
    rw [word_eq,Nat.mod_eq_of_lt (eval_fits c m i)]
  have read (j : ℕ) : rd (wr c m b (i.eval c m) ((E.lit 1).eval c m)) 13 j =
      if i.eval c m = j then 1 else rd m 13 j := by
    simp only [read_write,hb,addr,show 13%256=(13:ℕ) from rfl,true_and]
    rfl
  unfold observe
  split
  · rename_i p
    refine ⟨List.nodup_cons.mpr ⟨fun he => (h.mem _ |>.mp he).2 p.2.2,h.unique⟩,fun j => ?_⟩
    rw [List.mem_cons,h.mem,read]
    by_cases e : i.eval c m=j
    · subst j;simp [p.2.1]
    simp [e,Ne.symm e]
  rename_i p
  refine ⟨h.unique,fun j => ?_⟩
  rw [h.mem,read]
  split
  · rename_i e;subst j
    exact ⟨fun z => ⟨z.1,by decide⟩,fun z => ⟨z.1,fun he => p ⟨hb,z.1,he⟩⟩⟩
  rfl

end ShortcutRAM.Fast
