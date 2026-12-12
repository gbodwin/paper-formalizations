import OnlineReachabilityPreservers.TurnPacking

/-! Two outward extensions give a seven-bridge through the third vertex. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq I] [DecidableEq V] {rows : I → List V}
  {i j k : I} {x y z : V} {t : ℕ}

def outerRows (b : Bridge (Before rows) 5) : Finset I :=
  {b.arc 0,b.arc 1,b.arc 3,b.arc 4}

def outerVertices (b : Bridge (Before rows) 5) : Finset V :=
  {b.vertex 1,b.vertex 2,b.vertex 4,b.vertex 5}

def Through (i j k : I) (x y z : V) (b : Bridge (Before rows) 5) : Prop :=
  b.river = i ∧ b.vertex 0 = x ∧ b.vertex (Fin.last 6) = y ∧ b.vertex 3 = z ∧
    b.arc 2 = k ∧ b.arc (Fin.last 5) = j

private theorem add_three {A : Type*} [DecidableEq A] (a b c : A) (F : Finset A) :
    (insert a (insert b (insert c F))).card ≤ F.card+3 :=
  (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
    (Nat.succ_le_succ (card_insert_le ..))))

private theorem five {A : Type*} [DecidableEq A] (a b c d e : A) (S : Finset A) :
      (insert a (insert b (insert c (insert d (insert e S))))).card ≤ S.card+5 :=
    (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ (add_three ..))))

theorem through_avoiding (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (xy : Before rows i x y) (yz : Before rows j y z) (zx : Before rows k z x)
    (left : ExtendTurn rows t false k x z) (right : ExtendTurn rows t false j z y)
    (F : Finset I) (G : Finset V) (small : F.card+5 ≤ t) (low : G.card+5 ≤ t) :
    ∃ b : Bridge (Before rows) 5, Through i j k x y z b ∧
      Disjoint (outerRows b) F ∧ Disjoint (outerVertices b) G := by
  have rowBound := add_three i j k F
  have vertexBound := add_three x y z G
  obtain ⟨a,b,u,v,ab,_,_,ha,hb,hu,hv,xu,uv,vz⟩ :=
    left (insert i (insert j (insert k F))) (insert x (insert y (insert z G))) (by omega) (by omega)
  obtain ⟨c,d,w,q,cd,_,_,hc,hd,hw,hq,zw,wq,qy⟩ :=
    right (insert a (insert b (insert i (insert j (insert k F)))))
      (insert u (insert v (insert x (insert y (insert z G)))))
      ((five ..).trans small) ((five ..).trans low)
  simp only [mem_insert,not_or] at ha hb hc hd hu hv hw hq
  have vertices : Function.Injective (![x,u,v,z,w,q,y] : Fin 7 → V) := by
    apply List.nodup_ofFn.mp
    change [x,u,v,z,w,q,y].Nodup
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
    have := listBefore_ne xy
    have := listBefore_ne yz
    have := listBefore_ne zx
    have := uv.to_line.2.2
    have := wq.to_line.2.2
    grind
  have arcs : Function.Injective (![a,b,k,c,d,j] : Fin 6 → I) := by
    apply List.nodup_ofFn.mp
    change [a,b,k,c,d,j].Nodup
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
    grind
  let B : Bridge (Before rows) 5 :=
    ⟨![x,u,v,z,w,q,y],![a,b,k,c,d,j],i,vertices,arcs,by
      intro l
      fin_cases l
      · exact Ne.symm ha.1
      · exact Ne.symm hb.1
      · exact ik
      · exact Ne.symm hc.2.2.1
      · exact Ne.symm hd.2.2.1
      · exact ij,xy,by
      intro l
      fin_cases l
      · exact xu
      · exact uv
      · exact vz
      · exact zw
      · exact wq
      · exact qy⟩
  refine ⟨B,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · change Disjoint ({a,b,c,d} : Finset I) F
    simp only [disjoint_insert_left,disjoint_singleton_left]
    exact ⟨ha.2.2.2,hb.2.2.2,hc.2.2.2.2.2,hd.2.2.2.2.2⟩
  change Disjoint ({u,v,w,q} : Finset V) G
  simp only [disjoint_insert_left,disjoint_singleton_left]
  exact ⟨hu.2.2.2,hv.2.2.2,hw.2.2.2.2.2,hq.2.2.2.2.2⟩

end OnlineReachabilityPreservers.Detour
