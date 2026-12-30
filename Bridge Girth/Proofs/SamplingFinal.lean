import SampleScales
set_option autoImplicit false
namespace Bridge.Clean.Sampling
variable {P V X : Type} {s : Rows P V} {ps : List P} {vs : List V} {E : Edge P V}
  {a b q r t : P} {x y z u v : V} {h n d : Nat}
open scoped Classical
open Dye Time.Nest
variable {Y : Type} {l : List X} {m : List Y} {L C K p n' : Nat}

variable {T : Nat}

theorem theorem14 (hn : 0<n) (hp : 0<p) (sys : Feasible false n p 4 T) :
    Result n p T := by
  by_cases left : T≤64*n
  · exact .inl left
  by_cases right : T≤64*p
  · exact .inr (.inl right)
  obtain ⟨P,V,E,A,s,ps,vs,mode,D,f,rfl,rfl,rfl⟩ := sys
  change A=All at mode
  subst A
  obtain ⟨rank,inj⟩ := ranking ps
  let K := keep E rank
  have lin := D.linear rank inj
  have clean := (D.filtered K).solve (by omega : 0<s.length) sub.length_le
    (halfSize D.nd (D.sys.halfKeep f (by decide) rank)) (A:=All) (B:=All)
    (k:=4) (by unfold Respect;intros;trivial)
    (fun ref => ref.cutSix (D.filtered K).sys.orders (f.restrictTo K) lin (by decide))
  obtain ⟨u,qs,ws,data,free,_,_,rows,cols,_⟩ := clean
  have planar : Linear (induced (restrict E K) u) :=
    fun _ _ _ _ i j => lin i.2.2 j.2.2
  have board : Board _ _ _ _ := ⟨data,planar,free⟩
  obtain ⟨pl,ub,r⟩ := unitScale hp (by omega : 64*ps.length≤s.length)
  obtain ⟨pd,ub',c⟩ := unitScale hn (by omega : 64*vs.length≤s.length)
  have col := (cols.dense (by omega)).2
  have row' := (rows.dense (by omega)).2
  have bound := alternative board rows.size.1 pl pd
    (fun a i => r _ (row' a i).1 (row' a i).2)
    (fun a i => by
      have z := c _ (col a i).1 (col a i).2
      exact ⟨by omega,z.2⟩)
  apply finish ub ub'
  rcases bound with h|h
  · exact .inl (Nat.le_trans h (Nat.mul_le_mul_left G (Nat.pow_le_pow_left rows.size.2 _)))
  exact .inr (Nat.le_trans h (Nat.mul_le_mul_left B rows.size.2))

theorem theorem8 (hn : 0<n) (hp : 0<p) (opt : Maximum false n p 4 T) :
    Result n p T := theorem14 hn hp opt.1
end Bridge.Clean.Sampling
