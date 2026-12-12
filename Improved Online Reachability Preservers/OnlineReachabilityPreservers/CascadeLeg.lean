import OnlineReachabilityPreservers.SpanTicket

/-! A second reserve makes every comparison in any selected block
reversible twice, with the two auxiliary routes on disjoint sets of paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cascade
open Detour OnlineReachabilityPreservers.Span Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p r k W : ℕ} {rows : Fin p → List (Fin n)}
  {T U : Fin p → Finset (Fin n)} {i j a : Fin p} {x y z : Fin n}

structure Leg (rows : Fin p → List (Fin n)) (T U : Fin p → Finset (Fin n))
    (r : ℕ) (i : Fin p) (x y : Fin n) : Prop where
  live : (T i).Nonempty
  step : Before rows i x y
  flip : ∀ q : ℕ, q ≤ 1 → ∀ u, x = u ∨ Before rows i x u → Trip rows T U y u [q,i.val+2] (r+4)

theorem Leg.go (e : Leg rows T U r i x y) : Trip rows T U x y [i.val+2] 1 :=
  .single e.live e.step

theorem legs (s : Double rows W r T)
    (trigger : ∃ P x, x ∈ T P ∧ ActiveCross rows W T P x (r+3)) :
    ∃ U, ∀ i x y, Before rows i x y → y ∈ T i →
      block rows W i x = block rows W i y → Leg rows T U r i x y := by
  obtain ⟨P,a,ha,hit⟩ := trigger
  obtain ⟨U,sub,base,spare⟩ := s
  refine ⟨U,fun i x z st hx same => ⟨⟨_,hx⟩,st,fun q small u xu => ?_⟩⟩
  have live : (T i).Nonempty := ⟨_,hx⟩
  suffices ∃ y u, Route rows z y u ∧ u.Nodup ∧ u.length ≤ r+3 ∧
      y ∈ rows i ∧ block rows W i y < block rows W i z ∧
      ∀ l ∈ u, ticket T U l = q by
    obtain ⟨y,aux,path,nd,len,on,lt,mark⟩ := this
    rw [← same] at lt
    have first : Before rows i y x :=
      ⟨on,st.1,lt_of_not_ge fun ge => lt.not_ge (Nat.div_le_div_right ge)⟩
    have e : Before rows i y u := by
      rcases xu with rfl|e
      · exact first
      exact ⟨on,e.2.1,first.2.2.trans e.2.2⟩
    have part : Trip rows T U z y [q] (r+3) :=
      fun _ => ⟨_,path,nd,len,fun l m => List.mem_singleton.mpr (mark l m)⟩
    exact part.join (.single live e)
  rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
  · obtain ⟨v,b,path,nd,off,len,on,lt,_⟩ := hit
    obtain ⟨y,u,ret,nu,_,lu,ym,less,dead⟩ := base P a (sub P ha) (r+3) (by omega)
      ⟨v,b,path,nd,off,len,on,lt⟩ _ _ (sub _ hx)
    refine ⟨_,_,ret,nu,lu,ym,less,fun l m => ?_⟩
    have empty : T l = ∅ := subset_empty.mp ((sub l).trans_eq (dead l m))
    simp [ticket,empty,dead l m]
  obtain ⟨y,u,path,nu,_,lu,ym,less,dead⟩ := spare P a ha hit _ _ hx
  refine ⟨_,_,path,nu,lu,ym,less,fun l m => ?_⟩
  simp [ticket,(dead l m).2,(dead l m).1]

structure Base (rows : Fin p → List (Fin n)) (k : ℕ) : Prop where
  one : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y
  cycle : NoCycle rows 2
  free : BridgeFree (Before rows) k
  low : 7 ≤ k

namespace Base
variable (h : Base rows k)
include h

theorem miss (ij : i ≠ j) (xy : Before rows i x y) (yz : Before rows j y z)
    (ai : a ≠ i) (aj : a ≠ j) (ax : x ∈ rows a) (az : z ∈ rows a) : False := by
  have xz : x ≠ z := by
    rintro rfl
    exact listBefore_ne xy (h.one ij xy.1 yz.2.1 xy.2.1 yz.1)
  rcases listBefore_total (paths := rows) ax az xz with e | e
  · exact (h.free (by have := h.low; omega)).false (threeListBridge ij ai aj xy yz e)
  exact h.cycle e (.cons xy (.single yz)) (by simp [ij]) (by simp [ai,aj]) (by simp)

theorem fork {w : Fin n} (ij : i ≠ j) (aj : a ≠ j)
    (xy : Before rows i x y) (xw : Before rows a x w)
    (yj : y ∈ rows j) (wj : w ∈ rows j) : y = w := by
  by_contra ne
  have ia : i ≠ a := by
    rintro rfl
    exact ne (h.one ij xy.2.1 yj xw.2.1 wj)
  rcases listBefore_total (paths := rows) yj wj ne with e|e
  · exact h.miss ij xy e ia.symm aj xw.1 xw.2.1
  exact h.miss aj xw e ia ij xy.1 xy.2.1

end Base
end OnlineReachabilityPreservers.Cascade
