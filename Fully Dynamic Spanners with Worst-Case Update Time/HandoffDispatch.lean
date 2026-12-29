import HandoffWorker
namespace DynamicSpanners.Regroup.Link
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

abbrev Stack (V : Type*) := Scene V × Scene V
abbrev Master (V : Type*) := Bank V × Bank V
abbrev Instr (V : Type*) := Sum (Op V) (Op V)

def tag : Instr V → Edge V := Sum.elim Op.tag Op.tag
def drive (g : Stack V) : Instr V → Stack V
  | .inl z => (act g.1 z,g.2)
  | .inr z => (g.1,act g.2 z)
def allowed (K : ℕ) (g : Stack V) : Instr V → Prop
  | .inl z => legal K g.1 z
  | .inr z => legal K g.2 z
def Proper (K : ℕ) (g : Stack V) : List (Instr V) → Prop
  | [] => True
  | z::zs => allowed K g z ∧ Proper K (drive g z) zs

omit [Fintype V] in
theorem join (K : ℕ) (g : Stack V) (l r : List (Instr V)) :
    Proper K g (l++r) ↔ Proper K g l ∧ Proper K (l.foldl drive g) r := by
  induction l generalizing g with
  | nil => simp [Proper]
  | cons z zs ih => simp only [List.cons_append,Proper,List.foldl_cons,ih,and_assoc]

omit [Fintype V] in
theorem lift {K : ℕ} {g : Scene V} {l : List (Op V)} (ok : Trace K g l) (p : Scene V) :
    Proper K (g,p) (l.map Sum.inl) ∧ (l.map Sum.inl).foldl drive (g,p) = (l.foldl act g,p) ∧
    Proper K (p,g) (l.map Sum.inr) ∧ (l.map Sum.inr).foldl drive (p,g) = (p,l.foldl act g) := by
  induction l generalizing g with
  | nil => exact ⟨trivial,rfl,trivial,rfl⟩
  | cons z zs ih =>
    rw [Trace] at ok
    obtain ⟨a,b,c,e⟩ := ih ok.2
    exact ⟨⟨ok.1,a⟩,b,⟨ok.1,c⟩,e⟩

omit [Fintype V] in
theorem pad (K m : ℕ) (g : Stack V) (e : Edge V) :
    let ps : List (Instr V) := List.replicate m (.inl (.idle e))
    Proper K g ps ∧ ps.foldl drive g = g := by
  induction m with
  | zero => exact ⟨trivial,rfl⟩
  | succ m ih =>
    dsimp only
    rw [List.replicate_succ]
    exact ⟨⟨trivial,ih.1⟩,ih.2⟩

def Aligned (K d : ℕ) (s : Master V) :=
  s.1.ok ∧ s.2.ok ∧ s.2.graph = residual d (s.1.book K)
def view (K : ℕ) (s : Master V) := (s.1.view K,s.2.view K)
def start (V : Type*) [LinearOrder V] := (empty (V:=V), empty (V:=V))

theorem initial (K d : ℕ) : Aligned K d (start V) := by
  refine ⟨init,init,?_⟩
  symm
  apply eq_empty_of_forall_notMem
  rintro ⟨u,v⟩ h
  have n := (contained (fits_layout K _ _ (init (V:=V))).1 ∅ d).2
  have b := n (u:=u) (v:=v) (Or.inl h)
  simp [Adj,empty] at b

def dispatch (K d : ℕ) (s : Master V) (e : Edge V) : Master V × List (Instr V) :=
  let p := edit K s.1 e
  let j := route K s.2 (plan K d s.1 e)
  let l := p.2.map Sum.inl ++ j.2.map Sum.inr
  ((p.1,j.1),l ++ List.replicate (91-l.length) (.inl (.idle e)))

theorem dispatch_ok {K d : ℕ} (hp : 0<K) {s : Master V} (a : Aligned K d s) (e : Edge V) :
    let z := dispatch K d s e
    z.1.1.graph = flip s.1.graph e ∧ Aligned K d z.1 ∧ z.2.length = 91 ∧
      Proper K (view K s) z.2 ∧ z.2.foldl drive (view K s) = view K z.1 := by
  let p := edit K s.1 e
  let j := route K s.2 (plan K d s.1 e)
  let l : List (Instr V) := p.2.map Sum.inl ++ j.2.map Sum.inr
  obtain ⟨x,o,c,t,b⟩ := edit_ok hp a.1 e
  obtain ⟨m,g,_⟩ := plan_ok d hp a.1 e
  obtain ⟨y,o',c',t',b'⟩ := route_ok hp a.2.1 (plan K d s.1 e)
  rw [a.2.2,g] at y
  have ll : l.length ≤ 91 := by
    unfold l p j;rw [List.length_append,List.length_map,List.length_map];omega
  obtain ⟨u,r,_,_⟩ := lift t (s.2.view K)
  obtain ⟨_,_,v,w⟩ := lift t' (p.1.view K)
  rw [b] at r
  rw [b'] at w
  have steps : Proper K (view K s) l := by
    rw [join]
    exact ⟨u,r.symm ▸ v⟩
  have endState : l.foldl drive (view K s) = view K (p.1,j.1) := by
    rw [List.foldl_append]
    exact (congrArg ((j.2.map Sum.inr).foldl drive) r).trans w
  have padOk := pad K (91-l.length) (view K (p.1,j.1)) e
  refine ⟨x,⟨o,o',y⟩,?_,?_,?_⟩
  · change (l ++ List.replicate (91-l.length) (Sum.inl (Op.idle e))).length = _
    rw [List.length_append,List.length_replicate];omega
  · apply (join ..).mpr
    exact ⟨steps,endState.symm ▸ padOk.1⟩
  · change (l ++ List.replicate (91-l.length) (Sum.inl (Op.idle e))).foldl drive (view K s) = _
    rw [List.foldl_append,endState]
    exact padOk.2

def history (K d : ℕ) (E : ℕ → Edge V) : ℕ → Master V
  | 0 => start V
  | i+1 => (dispatch K d (history K d E i) (E i)).1

def graph (E : ℕ → Edge V) : ℕ → Graph V
  | 0 => ∅
  | i+1 => flip (graph E i) (E i)

theorem history_ok {K : ℕ} (hp : 0<K) (d : ℕ) (E : ℕ → Edge V) (i : ℕ) :
    Aligned K d (history K d E i) ∧ (history K d E i).1.graph = graph E i := by
  induction i with
  | zero => exact ⟨initial ..,rfl⟩
  | succ i ih =>
    have a := dispatch_ok hp ih.1 (E i)
    rw [history,graph,← ih.2]
    exact ⟨a.2.1,a.1⟩
end DynamicSpanners.Regroup.Link
