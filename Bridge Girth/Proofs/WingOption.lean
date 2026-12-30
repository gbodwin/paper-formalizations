import WingFour
set_option autoImplicit false
/- Finite girth under reachability closure. Free, Feasible and Maximum are the original tests. -/
namespace Bridge.Clean.Wing.Option
open Strong
variable {P Q V W : Type} {E : Edge P V} {A : P → P → Prop}
  {F : Edge Q W} {B : Q → Q → Prop} {f : Q → P} {g : W → V}
  {k m : Nat} {r : P} {v : Nat → V} {e : Nat → P} {o : Bool}
  {s : Rows P V} {ps : List P} {vs : List V}

def Excludes (E : Edge P V) (A : P → P → Prop) (k : Nat) :=
  ∀ ⦃r m v e⦄, m+1≤k → Walk E A r m v e → False

def Stable (o : Bool) (E : Edge P V) (A : P → P → Prop) (k : Nat) :=
  ∀ {Q W : Type} {F : Edge Q W} {B : Q → Q → Prop} {f : Q → P} {g : W → V},
    Mode o B → Refinement E A F B f g → Free F B k

theorem ordinary (h : Excludes E A k) : Free E A k :=
  fun _ _ _ _ p w => h p w.toWalk

theorem inheritTest (a : Orders E) (ref : Refinement E A F B f g)
    (h : Excludes E A k) : Excludes F B k := by
  intro t l u j p w
  obtain ⟨i,b,x,y,z⟩ := trimParent a ref w
  exact h (by omega : i+1≤k) z

theorem equivalence (a : Orders E) (mo : Mode o A) :
    Stable o E A k ↔ Excludes E A k := by
  refine ⟨?_, fun h _ _ _ _ _ _ _ ref => ordinary (inheritTest a ref h)⟩
  intro stable t l u j p w
  have z : HasWalk E (only A t) l :=
    ⟨t,u,j,w.pos,w.river,w.step,fun i h => ⟨w.prior i h,rfl⟩,w.diff⟩
  obtain ⟨i,b,⟨s,x,y,z⟩,short⟩ := z.shortest
  have eq := (z.prior 0 z.pos).2
  subst s
  have ref := pieceRefinement a z short
  have bad := pieceWitness a z short
  cases o
  · change A=All at mo;subst A
    exact stable (B:=All) rfl ⟨ref.maps,fun _ _ _ _ => trivial,ref.blocks⟩
      (by omega : i+1≤k) (r:=(t,0)) (v:=x) (e:=fun h => (y h,i-h))
      ⟨⟨bad.pos,bad.river,bad.step,fun _ _ => trivial,bad.diff⟩,bad.nodes,bad.paths⟩
  exact stable (Strict.lift mo) ref (by omega : i+1≤k) bad

theorem small (a : Orders E) (free : Free E A k) (hk : k≤3) :
    Excludes E A k := by
  intro t l u j p w
  obtain ⟨i,b,⟨s,x,y,z⟩,mn⟩ := (show HasWalk E A l from ⟨t,u,j,w⟩).shortest
  apply free (by omega : i+1≤k) (r:=s) (v:=x) (e:=y)
  refine ⟨z,z.simple a mn,?_⟩
  intro h j s t e
  have gap : Gap E 1 := by intro _ _ _ _ _ _ _;omega
  have := (z.repeatBound a mn gap s t e).2
  omega

theorem six (D : Data E s ps vs) (free : Free E All k) (hk : k≤6) :
    ∃ K, s.length ≤ 2*(retained s K).length ∧ Excludes (restrict E K) All k := by
  by_cases x : k≤3
  · refine ⟨fun _ _ => True,?_,small (D.sys.restrictTo _).orders (free.restrictTo _) x⟩
    have eq : retained s (fun _ _ => True) = s := List.filter_eq_self.mpr (by intros;simp)
    rw [eq];omega
  obtain ⟨rank,inj⟩ := ranking ps
  let K := keep E rank
  have L := D.linear rank inj
  have g := noBypassOfGap (D.filtered K).sys.orders (free.restrictTo K) L.gap L hk
  exact ⟨K,halfSize D.nd (D.sys.halfKeep free (by omega) rank),
    fun r m v e b w => g m (by omega) ⟨r,v,e,w⟩⟩
end Bridge.Clean.Wing.Option
