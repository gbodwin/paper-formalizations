import NetworkEdge
set_option autoImplicit false
namespace Bridge.Clean.Network
open Offline Offline.Cut Sampling Dye
open scoped Classical
variable {P V W I : Type} {s : Rows P V} {E : Edge P V} {color : P → I}
    {L : I → Nat → W → Prop} {ps : List P} {vs : List V} {ws : List W}
    {t k b : Nat} {r : P} {x : V} {y : W} {f : W → V → Prop}
open Node
variable {C : List (Link P V W)} {a u : Node P V W}

def gate (z : V × W) : Link P V W := (inp z.2 z.1,out z.2 z.1)
def slots (vs : List V) (ws : List W) : List (Link P V W) :=
  (table vs (fun _ => ws)).map gate

def nodes (ps : List P) (vs : List V) (ws : List W) :=
  ps.map src ++ ps.map dst ++ (slots (P:=P) vs ws).map Prod.fst ++
    (slots (P:=P) vs ws).map Prod.snd

def Space (G : Node P V W → Node P V W → Prop) (ds : List P) (n N : Nat) :=
  ∃ (us : List (Node P V W)) (paid : List (Link P V W)), us.length≤n ∧ paid.length≤N ∧
    (∀ a u, G a u → a∈us ∧ u∈us ∧ (toll a=1 → (a,u)∈paid)) ∧
    ∀ r∈ds, src r∈us ∧ dst r∈us

theorem space (d : Data E s ps vs) (sup : ∀ i j y, L i j y → y∈ws)
    {ds : List P} (subp : ds ⊆ ps) {n : Nat}
    (fit : 2*(vs.length*ws.length)+2*ps.length≤n) :
    Space (Arc s E color L t f) ds n (vs.length*ws.length) := by
  let us := nodes ps vs ws
  have terminals : ∀ i∈ps, src i∈us ∧ dst i∈us := by
    intro i h
    simp [us,nodes,h]
  have cell : ∀ x∈vs, ∀ y∈ws, inp y x∈us ∧ out y x∈us ∧
      (inp y x,out y x)∈slots (P:=P) vs ws := by
    intro x a y b
    have h : (inp y x,out y x)∈slots (P:=P) vs ws :=
      List.mem_map.mpr ⟨(x,y),member.mpr ⟨a,b⟩,rfl⟩
    exact ⟨List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_map.mpr ⟨_,h,rfl⟩)))),List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,h,rfl⟩)),h⟩
  refine ⟨us,slots vs ws,?_,?_,?_,fun i a => terminals _ (subp a)⟩
  · simp only [us,nodes,List.length_append,List.length_map,slots,Sampling.size,Dye.const]
    omega
  · simp [slots,Sampling.size,Dye.const]
  intro a u e
  cases e with
  | enter i l => exact ⟨(terminals _ (d.row _ i)).1,(cell _ (d.col _ i) _ (sup _ _ _ l)).1,
      by simp [toll]⟩
  | exit i l => exact ⟨(cell _ (d.col _ i) _ (sup _ _ _ l)).2.1,(terminals _ (d.row _ i)).2,
      by simp [toll]⟩
  | step e _ i l => exact ⟨(cell _ (d.col _ (d.sys.support e).1) _ (sup _ _ _ i)).2.1,
      (cell _ (d.col _ (d.sys.support e).2) _ (sup _ _ _ l)).1,by simp [toll]⟩
  | gate m h _ =>
    obtain ⟨_,i⟩ := m
    obtain ⟨_,_,l⟩ := h
    obtain ⟨z,b,c⟩ := cell _ (d.col _ i) _ (sup _ _ _ l)
    exact ⟨z,b,fun _ => c⟩
end Bridge.Clean.Network
