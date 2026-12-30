import Retire
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}


variable {B L : Nat}

def Yield (n p T : Nat) := ∃ (P V : Type) (E : Edge P V) (s : Rows P V)
    (ps : List P) (vs : List V) (A : P → P → Prop),
    Data E s ps vs ∧ Strict A ∧ Separated E A ∧
    vs.length=n ∧ ps.length ≤ p ∧ T ≤ s.length

theorem keepRows (D : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k)
    (cap : ∀ r, mass s Prod.fst r ≤ L) :
    ∃ T, Yield vs.length ps.length T ∧ s.length ≤ T + (vs.length-1)*L := by
  obtain ⟨i,le,safe⟩ := retire D o free
  let K := fun r (_ : V) => r ∉ i
  have dt := D.filtered K
  refine ⟨_,⟨_,_,_,_,_,_,_,dt,o,safe,rfl,Nat.le_refl _,Nat.le_refl _⟩,?_⟩
  have loss := capacity (select s (fun z => z.1 ∈ i)) Prod.fst i L
    (fun _ h => (sel.mp h).2) (fun r _ => Nat.le_trans (mono sub) (cap _))
  have split : (select s (fun z => z.1 ∈ i)).length + (retained s K).length =
      s.length := part s (fun z => z.1 ∈ i)
  have := Nat.mul_le_mul_right L le
  omega

theorem scatterRows (D : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k)
    (pd : 0<d) (cap : ∀ z ∈ s, mass s Prod.fst z.1 ≤ L*d) :
    ∃ T, Yield vs.length (ps.length*d) T ∧ s.length ≤ 2*(T+vs.length*(2*(L+1))) := by
  obtain ⟨f,t,ts,le,fit,short⟩ := halve D pd cap
  obtain ⟨qs,ql,dt⟩ := copied (D.subsetRows ts) f fit
  obtain ⟨T,⟨_,_,_,_,_,_,_,sys,a,g,v,b,h⟩,cost⟩ := keepRows dt o.lift
    (fun k => islands ((free k).restrictTo (inc t)) f) (L := 2*(L+1))
    (fun r => by rw [massMap]; exact short r)
  refine ⟨T,⟨_,_,_,_,_,_,_,sys,a,g,v,Nat.le_trans b ql,h⟩,?_⟩
  rw [List.length_map] at cost
  have := Nat.mul_le_mul_right (2*(L+1)) (show vs.length-1 ≤ vs.length by omega)
  omega

theorem seedYield (n p : Nat) (hn : 0<n) : Yield n p p := by
  let l := List.range p
  let t := l.map (fun i => (i,0))
  have mem : ∀ x ∈ t, x.1 ∈ l ∧ x.2 = 0 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact ⟨hi,rfl⟩
  refine ⟨Nat,Nat,fun _ _ _ => False,t,l,List.range n,(· < ·),
    ⟨⟨fun a => a,fun a => a.elim,fun a => a.elim,?_⟩,
    mapDistinct List.nodup_range (fun _ _ _ _ eq => (Prod.mk.inj eq).1),
    List.nodup_range,List.nodup_range,fun x hx => (mem x hx).1,?_⟩,Thick.natStrict,
    fun _ _ _ e => e.elim,List.length_range,by simp [l],by simp [t,l]⟩
  · intro q x y a b ne
    exact False.elim (ne (((mem (q,x) a).2).trans (mem (q,y) b).2.symm))
  intro x hx; rw [(mem x hx).2]; exact List.mem_range.mpr hn

end Bridge.Clean.Hop.Core
