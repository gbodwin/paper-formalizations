import RestorableShortestPaths.RawVotes

/-! Private delay offers and suffix marks sent along incident ports.
The head transmission uses a neighbor's decoded offer. Later transmissions
use only that neighbor's previous batch. -/
namespace RestorableShortestPaths.Distributed.Truncated.PortMarks
open Binary Local Blocks
open RestorableShortestPaths.Label (readID readID_code)

variable {n m q j σ c bits : Nat} {G : Graph (Fin n)} {P : Neighbors n}
  {S : Finset (Fin n)} {A : State n} {ρ : Family (Fin n)} {w : Arc (Fin n) → Int}
  {x y s : Fin n} {a : Shift (addresses₁ n) q}

abbrev PacketList := List Bits
abbrev Marks (n q : Nat) := Fin n → Fin n → Option (Mark n q)

def offer (σ : Nat) (A : State n) (a : Shift (addresses₁ n) q) (x y : Fin n) : PacketList :=
  (batch σ (Offers A a x y)).map fun z => tag z.1 (vertexCode z.2)

def decode (n q : Nat) (word : Bits) : Option (Fin n × Fin q) := do
  let (s,v) ← untag n word
  return (s,← readID q v)

theorem decode_offer (s : Fin n) (d : Fin q) :
    decode n q (tag s (vertexCode d)) = some (s,d) := by
  simp [decode,untag_tag,readID_code]

theorem offers (σ : Nat) (A : State n) (a : Shift (addresses₁ n) q) (x y : Fin n) :
    (offer σ A a x y).filterMap (decode n q) = batch σ (Offers A a x y) := by
  simp [offer,List.filterMap_map,decode_offer]

def packets (σ : Nat) (u : Fin n → Option (Mark n q)) : PacketList :=
  (batch σ u).map fun z => markWord z.1 z.2

theorem read_packets (σ : Nat) (u : Fin n → Option (Mark n q)) :
    (packets σ u).filterMap (readMark n q) = batch σ u := by
  simp [packets,List.filterMap_map,mark_decode]

def bounded (n c σ : Nat) (v : PacketList) :=
  v.length ≤ σ ∧ ∀ b ∈ v, b.length ≤ allowance n c

theorem limits (h : WireLimit n c bits q) (σ : Nat) (A : State n) (a : Shift (addresses₁ n) q)
    (x y : Fin n) (u : Fin n → Option (Mark n q)) :
    bounded n c σ (offer σ A a x y) ∧ bounded n c σ (packets σ u) := by
  constructor
  · refine ⟨by rw [offer,List.length_map]; exact batch_bound ..,?_⟩
    intro b hb
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
    exact h.offer _ _
  · refine ⟨by rw [packets,List.length_map]; exact batch_bound ..,?_⟩
    intro b hb
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
    exact h.mark _ _

def readPort (xs : List (Fin n)) (x : Fin n) (raw : Fin n → PacketList) :=
  if x ∈ xs then raw x else []

def first (x : Fin n) (ports : List (Fin n)) (parents : Fin n → Option (Fin n))
    (mine : Fin n → Fin n → Fin q) (raw : Fin n → PacketList) (s : Fin n) :
    Option (Mark n q) := do
  let y ← parents s
  let d ← ((readPort ports y raw).filterMap (decode n q)).lookup s
  return ⟨(y,x),d,mine y s⟩

def advance (q : Nat) (ports : List (Fin n)) (parents : Fin n → Option (Fin n))
    (raw : Fin n → PacketList) (s : Fin n) : Option (Mark n q) := do
  let y ← parents s
  ((readPort ports y raw).filterMap (readMark n q)).lookup s

def run (P : Neighbors n) (σ : Nat) (A : State n) (a : Shift (addresses₁ n) q) :
    Nat → Marks n q
  | 0 => fun x => first x (P x) (fun s => (A x s).bind Label.parent)
      (privateWord a x) (fun y => offer σ A a y x)
  | j+1 => fun x => advance q (P x) (fun s => (A x s).bind Label.parent)
      (fun y => packets σ (run P σ A a j y))

theorem match_run {H : Nat} (hp : Input G P) (h : Preparation G A a bits σ H)
    (j : Nat) (hj : j < H) (x s : Fin n) : run P σ A a j x s = marked A a s j x := by
  have par {s : Fin n} (u v : Fin n) (hy : (basePlan (row A s)).parent u = some v) : v ∈ P u :=
    (hp u v).mpr (G.symm (h.port hy))
  induction j generalizing x s with
  | zero =>
    simp only [run,first,marked]
    change ((basePlan (row A s)).parent x).bind _ = _
    cases eq : (basePlan (row A s)).parent x with
    | none => rfl
    | some y =>
      simp only [Option.bind_some,readPort,par x y eq,ite_true,offers,
        h.offered eq]
      rfl
  | succ j ih =>
    simp only [run,advance,marked]
    change ((basePlan (row A s)).parent x).bind _ = _
    cases eq : (basePlan (row A s)).parent x with
    | none => rfl
    | some y =>
      have eqr : run P σ A a j y = fun s => marked A a s j y := funext (ih (by omega) y)
      simp only [Option.bind_some,readPort,par x y eq,ite_true,read_packets,eqr,
        batch_lookup (h.ancestors y j (by omega))]

def messages (P : Neighbors n) (σ : Nat) (A : State n) (a : Shift (addresses₁ n) q)
    (s x : Fin n) (H : Nat) :=
  (List.range H).filterMap fun j => run P σ A a j x s

def table (P : Neighbors n) (σ : Nat) (A : State n) (a : Shift (addresses₁ n) q)
    (H : Nat) (x s : Fin n) : Option (Record n) :=
  (A x s).map fun d => ⟨d,((messages P σ A a s x H).map Mark.edge).reverse⟩

def base (P : Neighbors n) (A : State n) (a : Shift (addresses₁ n) q)
    (bits σ H : Nat) : Mail n :=
  fun x => stream bits H σ id (table P σ A a H x)

def delays (P : Neighbors n) (σ : Nat) (A : State n) (a : Shift (addresses₁ n) q)
    (H : Nat) (fallback : Fin q) (x : Fin n) : Shift (addresses₁ n) q :=
  fun i => let z := (id₁ n).symm i
           (seek z.2 (messages P σ A a z.1 x H)).getD fallback

variable {H : Nat}

theorem messages_eq (hp : Input G P) (h : Preparation G A a bits σ H)
    (hj : j ≤ H) (s x : Fin n) :
    messages P σ A a s x j = inbox A a s x j := by
  unfold messages inbox
  apply List.filterMap_congr
  intro i hi
  exact match_run hp h i ((List.mem_range.mp hi).trans_le hj) x s

theorem table_eq (hp : Input G P) (h : Preparation G A a bits σ H)
    (hj : j ≤ H) : table P σ A a j = baseTable A j := by
  funext x s
  simp [table,messages_eq hp h hj,inbox_eq,annotate,baseTable,gather,row,Function.comp_def]

theorem base_eq (hp : Input G P) (h : Preparation G A a bits σ H) :
    base P A a bits σ H = sendBase A bits σ H := by
  funext x
  simp only [base,sendBase,table_eq hp h le_rfl]

theorem delays_eq (hp : Input G P) (h : Preparation G A a bits σ H)
    (hj : j ≤ H) (fallback : Fin q) :
    delays P σ A a j fallback = recovered A a j fallback := by
  funext x i
  simp only [delays,recovered,messages_eq hp h hj]

end RestorableShortestPaths.Distributed.Truncated.PortMarks
