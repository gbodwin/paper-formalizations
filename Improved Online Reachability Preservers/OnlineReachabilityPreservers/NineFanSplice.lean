import OnlineReachabilityPreservers.NineFanTrace
import OnlineReachabilityPreservers.NineFanThreshold

/-! Each disjoint pair of arms gives an actual bridge of size ten.
The marked path crosses the terminal strictly inside its fourth comparison. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NineFan
open Finset Detour TerminalCut TerminalNine Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p h t : ℕ} {rows part : Family n p} {i R S : Fin p} {v x u y : Fin n}
  {a b : List (Fin p)}

theorem join_clean (one : (i :: R :: a).Nodup) (two : (i :: b).Nodup)
    (apart : List.Disjoint (R :: a) b) :
    (R :: (a ++ i::b)).Nodup := by
  change ((R::a) ++ i::b).Nodup
  refine List.nodup_append.mpr ⟨(List.nodup_cons.mp one).2,two,?_⟩
  intro j hj k hk eq
  subst k
  rcases List.mem_cons.mp hk with rfl|m
  · exact (List.nodup_cons.mp one).1 hj
  exact apart hj m

def Through (rows : Family n p) (i : Fin p) (v : Fin n) (R : Fin p)
    (a b : List (Fin p)) :=
  a.length = 3 ∧ b.length = 5 ∧
  ∃ B : Bridge (Before rows) 8, B.river = R ∧ B.vertex 9 = v ∧
    B.arc 8 < B.river ∧ B.arc 3 = i ∧ Before rows i (B.vertex 3) v ∧
    Before rows i v (B.vertex 4) ∧ List.ofFn B.arc = a ++ i::b

theorem splice (free : HalfBridgeFree (Before rows) 9)
    (arr : Entrance rows 3 v i R a) (ret : Loop rows i v S 6 b)
    (le : S ≤ R) (apart : List.Disjoint (R :: a) b) :
    Through rows i v R a b := by
  obtain ⟨size,nd,x,u,river,front,enter⟩ := arr
  obtain ⟨y,go,back,one,len⟩ := ret
  let G (j : Fin p) (z : Fin n) := z = v → j < R
  have first : Guarded rows G x u a :=
    front.mono (fun _ _ _ h => h) (fun _ _ ne eq => (ne eq).elim)
  have middle : Before rows i u y ∧ G i y :=
    ⟨⟨enter.1,go.2.1,enter.2.2.trans go.2.2⟩,fun eq => (listBefore_ne go eq.symm).elim⟩
  have last : Guarded rows G y v b :=
    back.mono (fun _ _ _ h => h) (fun _ _ h eq => (h eq).trans_le le)
  have clean := join_clean nd one apart
  have count : (a ++ i::b).length = a.length + 6 := by
    rw [List.length_append,List.length_cons,len]
  have cut : a.length = 3 := by
    by_contra bad
    obtain ⟨off,ok⟩ := List.nodup_cons.mp clean
    obtain ⟨d,small,B,eq,early⟩ := (first.append (.cons middle last)).bridge ok off river
      (show (a ++ i::b).length+1 ≤ 9 by omega)
    exact free small B (by rw [eq]; exact early rfl)
  have total : (a ++ i::b).length = 9 := by omega
  obtain ⟨B,id,stop,early,src,dst,order⟩ := fixed first middle last clean river total cut free
  refine ⟨cut,by omega,B,id,stop,id.symm ▸ early,?_,src.symm ▸ enter,dst.symm ▸ go,?_⟩
  · rw [order]
    change (a ++ i::b)[3]'(by omega) = i
    rw [List.getElem_append_right (by omega)]
    simp [cut]
  apply List.ext_getElem (by simp [total])
  intro j h k
  rw [List.getElem_ofFn]
  exact order _

end OnlineReachabilityPreservers.NineFan
