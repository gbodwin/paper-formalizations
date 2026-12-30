import FiniteChannel
set_option autoImplicit false
namespace Bridge.Clean.Hop.Gap.Short
open Dye Core Time.Nest Time.Nest.Scale Time.Nest.Scale.Six
variable {P V X : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k b T h d : Nat}
  {q a t r : P} {x y z u v : V} {F : Levels s E A b h} {f : P → Nat} {l j : List P}
  {R : P → V → Prop}
open scoped Classical
variable {c : Nat}
theorem localCount (D : Data E s ps vs) (o : Strict A)
    (free : Free E A k) (hk : 3≤k) (size : 4*d+1≤k) (room : vs.length < c^d)
    (F : Levels s E A b h) (f : P → Nat) (q : P) :
    mass (lit F f) (fun w => w.1.1) q ≤ mass s Prod.fst q*c + ps.length := by
  let pool := select (lit F f) (fun w => w.1.1=q)
  let pts := select s (fun i => i.1=q)
  have g : ∀ i∈pool, i∈meets s A ∧ i.1.1=q ∧ active F f q i.2.1 i.1.2 := by
    intro i m
    obtain ⟨u,e⟩ := sel.mp m
    obtain ⟨z,w⟩ := sel.mp u
    exact ⟨z,e,e ▸ (show active F f i.1.1 i.2.1 i.1.2 from w)⟩
  have limit : (pts.map Prod.snd).length < c^d := by
    rw [List.length_map]
    exact Nat.lt_of_le_of_lt (D.rowBound q) room
  refine Nat.le_trans (moore (highGirth D o free hk (d:=2*d) (by omega) F f q)
    (ps:=ps) (pool:=pool) (L:=fun i => i.1.2) (J:=fun i => i.2.1)
    (vs:=pts.map Prod.snd) (sub.nodup (sub.nodup (hitsND D.nd A)))
    ?_ (fun i m => (g i m).2.2) ?_ ?_ (Nat.le_refl _) limit) ?_
  · intro i m j n e h
    exact hitEq (g i m).1 (g j n).1 (Prod.ext ((g i m).2.1.trans (g j n).2.1.symm) h) e
  · intro i m
    exact List.mem_map.mpr ⟨(q,i.1.2),sel.mpr ⟨(touched (g i m).2.2).1,rfl⟩,rfl⟩
  · intro i m
    exact D.row (i.2.1,i.1.2) (touched (g i m).2.2).2
  · simp [pts,mass,count]

theorem countAll (D : Data E s ps vs) (o : Strict A)
    (free : Free E A k) (hk : 3≤k) (size : 4*d+1≤k) (room : vs.length < c^d)
    (F : Levels s E A b h) (f : P → Nat) :
    (lit F f).length ≤ s.length*c + ps.length*ps.length := by
  have z := mon (s:=ps) (f:=mass (lit F f) (fun w => w.1.1))
    (g:=fun q => mass s Prod.fst q*c+ps.length)
    (fun q _ => localCount D o free hk size room F f q)
  rw [add,Time.Trace.scaleR,Dye.const,totalMass D.labels D.row,
    totalMass (l:=lit F f) (f:=fun i => i.1.1) D.labels (fun i m => D.row _ (info (sel.mp m).1).2.1.1)] at z
  exact z

end Bridge.Clean.Hop.Gap.Short
