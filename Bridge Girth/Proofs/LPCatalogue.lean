import ThirdCutoff
set_option autoImplicit false
namespace Bridge.Clean.LP
open Std Lean.Grind
open OrderedRing
open scoped Classical
variable {R X : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {a b B : R} {xs : List X} {x : X}
attribute [local instance] Semiring.natCast Ring.intCast
variable {u : Env X R} {f g : Form X R} {fs : List (Form X R)}
open Network Node Dye
variable {P V W : Type} {G : Node P V W → Node P V W → Prop} {ds : List P}
    {key : X → P × List (Link P V W)} {l z : List X} {rs : List P} {K : Nat}

abbrev Column (P V W : Type) := P × List (Link P V W)
def ColumnOK (G : Node P V W → Node P V W → Prop) (ds : List P)
    (i : Column P V W) :=
  i.1∈ds ∧ RouteList G (.src i.1) (.dst i.1) i.2 ∧ i.2.Nodup ∧
    (i.2.map Prod.fst ++ [Node.dst i.1]).Nodup

theorem finiteColumns {n : Nat} (e : Exact G (Term ds) n) :
    ∃ L : Stream P V W, L.Nodup ∧ ∀ i, i∈L ↔ ColumnOK G ds i := by
  obtain ⟨us,_,_,links,_⟩ := e
  let code := fun z : Node P V W ⊕ Nat => match z with
    | .inl a => [a]
    | .inr _ => []
  let vs := us.flatMap code
  have inside : ∀ x, Sum.inl x∈us → x∈vs :=
    fun x i => List.mem_flatMap.mpr ⟨Sum.inl x,i,.head _⟩
  let net := Sampling.table vs (fun _ => vs)
  let large := Sampling.table ds (fun _ => Distance.words net net.length)
  obtain ⟨m,p,_,c⟩ := distinct large
  refine ⟨select m (ColumnOK G ds),sub.nodup p,fun i => ⟨fun h => (sel.mp h).2,?_⟩⟩
  intro h
  refine sel.mpr ⟨c (Sampling.member.mpr ⟨h.1,?_⟩),h⟩
  have a : i.2 ⊆ net := by
    intro z b
    obtain ⟨u,v⟩ := links _ _ ((tracked h.2.1).2 z b)
    exact Sampling.member.mpr ⟨inside _ u,inside _ v⟩
  exact Distance.inWords a (h.2.2.1.length_le_of_subset a)

def Index (P V W : Type) := Option (Column P V W)
noncomputable def coords (L : Stream P V W) := Option.none::L.map some

theorem board {n : Nat} (e : Exact G (Term ds) n) :
    ∃ L : Stream P V W, L.Nodup ∧ (∀ i, i∈L ↔ ColumnOK G ds i) ∧
      (coords L).Nodup ∧ Routes G ds L id := by
  obtain ⟨L,q,a⟩ := finiteColumns e
  refine ⟨L,q,a,List.nodup_cons.mpr ⟨by simp,mapDistinct q (fun _ _ _ _ e => Option.some.inj e)⟩,?_⟩
  intro i j
  obtain ⟨k,r,b,_⟩ := (a i).mp j
  exact ⟨k,r,b⟩
end Bridge.Clean.LP
