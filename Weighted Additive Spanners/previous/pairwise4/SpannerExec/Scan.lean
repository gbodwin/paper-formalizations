import SpannerExec.Decision
open Finset
namespace WA.Exec
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {F A : Ed V}
    {x y z : V} {Z : Finset V} {a : ℝ} {i k : ℕ}
structure Receipt (V : Type) where
  source : V
  target : V
  route : Route V

structure Output (V : Type) where
  graph : Ed V
  purchases : List (Receipt V)

/-- Every record is checked against exactly the graph present at that time. -/
inductive Legal (N : Network V) (S : Finset V) :
    Ed V → Ed V → List (Receipt V) → Prop where
  | stop {F : Ed V} : Legal N S F F []
  | cons {F H : Ed V} {x y : V} {r : Route V} {L : List (Receipt V)} (hx : x ∈ S) (hy : y ∈ S)
      (buy : Justified N F x y r) (later : Legal N S (F ∪ r.edges) H L) :
      Legal N S F H (⟨x,y,r⟩ :: L)

variable {H : Ed V} {S : Finset V} {L : List (Receipt V)}

omit [Fintype V] in
theorem Legal.extendHistory (trace : Legal N S F H L) {B : Ed V}
    (prev : History N.real S B F i) : History N.real S B H (i + L.length) := by
  induction trace generalizing i with
  | stop => exact prev
  | @cons F H x y r L hx hy buy later ih =>
    obtain ⟨m,Z,p⟩ := buy.2.2
    have paid : History N.real S B (F ∪ r.edges) (i+1) := by
      convert History.buy prev hx hy buy.1 p using 1
      ext; simp
    have h := ih paid
    rw [List.length_cons,show i+(L.length+1)=i+1+L.length by omega]
    exact h

omit [Fintype V] in
theorem Legal.history (trace : Legal N S F H L) : History N.real S F H L.length := by
  simpa using trace.extendHistory (History.start (G := N.real) (S := S) (F := F))

/-- One ordered scan suffices because adding edges preserves earlier answers. -/
def scan (N : Network V) (F : Ed V) : List (V × V) → Output V
  | [] => ⟨F,[]⟩
  | (x,y)::ps =>
    match request N F x y with
    | none => scan N F ps
    | some r =>
      let tail := scan N (F ∪ r.edges) ps
      ⟨tail.graph,⟨x,y,r⟩ :: tail.purchases⟩

theorem scan_spec (sub : F ⊆ N.E) (P : List (V × V)) (incl : ∀ p ∈ P, p ∈ S ×ˢ S) :
    let O := scan N F P
    Legal N S F O.graph O.purchases ∧ F ⊆ O.graph ∧ O.graph ⊆ N.E ∧
    ∀ p ∈ P, OK N.real O.graph (4*N.real.W) p := by
  induction P generalizing F with
  | nil => exact ⟨.stop,Subset.rfl,sub,by simp⟩
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hx,hy⟩ := mem_product.mp (incl _ List.mem_cons_self)
    have rest : ∀ p ∈ ps, p ∈ S ×ˢ S := fun p hp => incl _ (List.mem_cons_of_mem _ hp)
    rcases decision sub x y with ⟨e,ok⟩|⟨r,e,paid⟩
    · obtain ⟨trace,ext,sub',good⟩ := ih sub rest
      simp only [scan,e]
      refine ⟨trace,ext,sub',?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl|mem
      · exact ok.mono ext le_rfl
      exact good _ mem
    obtain ⟨_,_,path⟩ := paid.2.2
    have inc : F ∪ r.edges ⊆ N.E := union_subset sub path.sub
    obtain ⟨trace,ext,sub',good⟩ := ih inc rest
    simp only [scan,e]
    refine ⟨.cons hx hy paid trace,subset_union_left.trans ext,sub',?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|mem
    · intro _
      apply (path.use (subset_union_right.trans ext)).weaken
      dsimp
      linarith [N.real.nonneg]
    exact good _ mem

def demands (S : Finset V) : List (V × V) :=
  let vs := S.sort (· ≤ ·)
  vs.flatMap fun x => vs.map fun y => (x,y)

omit [Fintype V] in
theorem demands_iff {p : V × V} : p ∈ demands S ↔ p ∈ S ×ˢ S := by
  obtain ⟨x,y⟩ := p
  simp [demands,mem_sort]

omit [Fintype V] in
theorem query_count (S : Finset V) : (demands S).length = #S^2 := by
  let T := S.sort (· ≤ ·)
  have size : T.length = #S := by simp [T]
  have aux (L : List V) : (L.flatMap fun x => T.map fun y => (x,y)).length = L.length * T.length := by
    induction L with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.succ_mul,add_comm]
  change (T.flatMap fun x => T.map fun y => (x,y)).length = _
  rw [aux,size,sq]

def solve (N : Network V) (S : Finset V) : Output V :=
  scan N (initial N (degree #S)) (demands S)


end WA.Exec
