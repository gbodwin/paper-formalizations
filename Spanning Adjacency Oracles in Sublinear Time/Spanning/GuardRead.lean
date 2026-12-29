import Spanning.BlockTrial
import Spanning.GuardPair

/-! Incidence-slot density tests compiled as bounded-depth query trees.
The fixed decisions are reused on all edge queries. -/
namespace Spanning.Lower.Guard
open Finset Screen
variable {n q L : ℕ} {E : Type} [Fintype E] [DecidableEq E]

abbrev Slots (n : ℕ) (E : Type) := E → Tree n (Vertex n × Vertex n) 1

def port (n d : ℕ) : Slots n (Vertex n × Fin d) := fun a =>
  .call (.entry a.1 a.2.val) fun z => .done (a.1,if h : z < n then ⟨z,h⟩ else a.1)

def readSlot (g : Slots n E) (R : ReaderTree n q) (e : E) : Tree n Bool (q+1) :=
  chain (fun a => R a.1 a.2) (g e)

def answers (g : Slots n E) (I : Input n) (R : ReaderTree n q) : Finset E :=
  univ.filter fun e => ((readSlot g R e).run I).1 = true

def clean (g : Slots n E) (R : ReaderTree n q) :
    {L : ℕ} → (Fin L → E) → Tree n Bool ((q+1)*L)
  | 0, _ => .done true
  | L+1,w => chain (p := (q+1)*L) (fun yes : Bool =>
      if yes then .done false else clean g R (fun i : Fin L => w i.succ))
      (readSlot g R (w 0))

omit [DecidableEq E] in
theorem clean_spec (g : Slots n E) (I : Input n) (R : ReaderTree n q) (w : Fin L → E) :
    ((clean g R w).run I).1 = true ↔ ∀ i, w i ∉ answers g I R := by
  induction L with
  | zero => simp [clean,Tree.run]
  | succ L ih =>
    rw [clean,chain_run,Fin.forall_fin_succ]
    cases h : ((readSlot g R (w 0)).run I).1
    · simp [ih,answers,h]
    · simp [Tree.run,answers,h]

def prune (g : Slots n E) (R : ReaderTree n q) (w : Fin L → E) :
    ReaderTree n (q+(q+1)*L) := fun x y =>
  chain (p := q) (fun live => if live then R x y else .done false) (clean g R w)

theorem prune_spec (g : Slots n E) (I : Input n) (R : ReaderTree n q) (w : Fin L → E) :
    answers g I (prune g R w) = screen (answers g I R) w := by
  ext e
  have a := clean_spec g I R w
  cases h : ((clean g R w).run I).1
  · have no : ¬∀ i, w i ∉ answers g I R := fun u => by simpa [h] using a.mpr u
    rw [screen,ite_eq_right no]
    simp [answers,readSlot,prune,chain_run,h,Tree.run]
  · rw [screen,ite_eq_left (a.mp h)]
    simp [answers,readSlot,prune,chain_run,h]

def double (R T : ReaderTree n q) : ReaderTree n (q+q) := fun x y =>
  chain (fun a => transform (fun b => a || b) (T x y)) (R x y)

theorem double_spec (g : Slots n E) (I : Input n) (R T : ReaderTree n q) :
    answers g I (double R T) = answers g I R ∪ answers g I T := by
  ext e
  simp [answers,readSlot,double,chain_run,transform_run]

def probes (q d : ℕ) := q+(q+1)*(d*5)+(q+(q+1)*(d*5))

/-- For a d-regular input, success on oriented slots recovers success
on the projected graph on undirected edges, with bounded size. -/
def projected (g : Slots n E) (I : Input n) (S : Finset E) :=
  S.image fun e => let z := ((g e).run I).1; key z.1 z.2

theorem port_entry {d : ℕ} (I : Input n) (reg : ∀ v, I.degree v = d) (e : Vertex n × Fin d) :
    ((port n d e).run I).1.1 = e.1 ∧ ((port n d e).run I).1.2 ∈ I.neighbors e.1 := by
  have l : e.2.val < (I.neighbors e.1).length := by rw [← Input.degree,reg]; exact e.2.isLt
  have r : I.entry e.1 e.2.val = some ((I.neighbors e.1)[e.2.val]) :=
    List.getElem?_eq_getElem l
  simp only [port,Tree.run,Input.reply,r,Option.map_some,Option.getD_some]
  rw [dite_eq_left (Fin.isLt _)]
  exact ⟨trivial,List.getElem_mem l⟩

theorem projected_sub {d : ℕ} (I : Input n) (reg : ∀ v, I.degree v = d)
    (S : Finset (Vertex n × Fin d)) : projected (port n d) I S ⊆ I.graph := by
  intro e he
  obtain ⟨a,_,rfl⟩ := mem_image.mp he
  have h := port_entry I reg a
  apply (I.exactList _ _).mp
  rw [h.1]
  exact h.2

theorem projected_mono {d : ℕ} (I : Input n) (reg : ∀ v, I.degree v = d)
    (S T : Finset (Vertex n × Fin d)) (sub : S ⊆ T)
    (sp : Spans I.graph (projected (port n d) I S)) :
    Spans I.graph (projected (port n d) I T) := by
  apply spans_of_edges (projected_sub _ reg _)
  intro e he
  exact ((sp.2 _ _).mp (.edge he)).mono (image_mono _ sub)

end Spanning.Lower.Guard
