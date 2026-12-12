import OnlineReachabilityPreservers.SpanReserve

/-! Keep track of which active paths and which reserves a route uses.
Each reserve receives one number, irrespective of the route's length. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p k W g d e : ℕ} {rows : Fin p → List (Fin n)} {i : Fin p}
    {x y z : Fin n} {T U : Fin p → Finset (Fin n)} {b c : List ℕ}

def ticket (T U : Fin p → Finset (Fin n)) (i : Fin p) :=
  if (T i).Nonempty then i.val + 2 else if (U i).Nonempty then 1 else 0

def Trip (rows : Fin p → List (Fin n)) (T U : Fin p → Finset (Fin n))
    (x y : Fin n) (b : List ℕ) (d : ℕ) : Prop :=
  b.Nodup → ∃ a, Route rows x y a ∧ a.Nodup ∧ a.length ≤ d ∧ ∀ j ∈ a, ticket T U j ∈ b

theorem Trip.single (live : (T i).Nonempty) (xy : Before rows i x y) :
    Trip rows T U x y [i.val+2] 1 := by
  intro _
  exact ⟨[i],.single xy,by simp,le_rfl,by simp [ticket,live]⟩

theorem Trip.join (l : Trip rows T U x y b d) (r : Trip rows T U y z c e) :
    Trip rows T U x z (b++c) (d+e) := by
  intro nd
  obtain ⟨lb,rc,diff⟩ := List.nodup_append.mp nd
  obtain ⟨a,ra,na,la,ma⟩ := l lb
  obtain ⟨u,ru,nu,lu,mu⟩ := r rc
  refine ⟨_,ra.append ru,List.nodup_append.mpr ⟨na,nu,?_⟩,by simp only [List.length_append]; omega,?_⟩
  · rintro j hj l hl rfl
    exact diff _ (ma _ hj) _ (mu _ hl) rfl
  intro j m
  exact List.mem_append.mpr ((List.mem_append.mp m).imp (ma j) (mu j))

theorem Trip.clash (trip : Trip rows T U x y b d) (free : BridgeFree (Before rows) k)
    (live : (T i).Nonempty) (step : Before rows i x y) (small : d+1 ≤ k)
    (ok : ((i.val+2) :: b).Nodup) : False := by
  obtain ⟨off,nd⟩ := List.nodup_cons.mp ok
  obtain ⟨a,r,na,len,m⟩ := trip nd
  have eq : ticket T U i = i.val+2 := by simp [ticket,live]
  exact r.forbidden na (fun h => off (eq ▸ m i h)) step (by omega) free

theorem Double.trips (w : Trace rows W k g T) (s : Double rows W g T)
    (trigger : ∃ P x, x ∈ T P ∧ ActiveCross rows W T P x (g+3)) :
    ∃ U, ∀ j, j < w.l → ∀ q : ℕ, q ≤ 1 →
      Trip rows T U (w.v (j+1)) (w.v j) [q,(w.r j).val+2] (g+4) := by
  obtain ⟨P,a,ha,hit⟩ := trigger
  obtain ⟨U,sub,base,spare⟩ := s
  refine ⟨U,fun j jl q small => ?_⟩
  have hx := w.hit j jl
  have live : (T (w.r j)).Nonempty := ⟨_,hx⟩
  suffices ∃ y u, Route rows (w.v (j+1)) y u ∧ u.Nodup ∧ u.length ≤ g+3 ∧
      y ∈ rows (w.r j) ∧ block rows W (w.r j) y < block rows W (w.r j) (w.v (j+1)) ∧
      ∀ l ∈ u, ticket T U l = q by
    obtain ⟨y,u,r,nd,len,on,lt,mark⟩ := this
    rw [← w.same j jl] at lt
    have e : Before rows (w.r j) y (w.v j) :=
      ⟨on,(w.step j jl).1,lt_of_not_ge fun ge => lt.not_ge (Nat.div_le_div_right ge)⟩
    have part : Trip rows T U (w.v (j+1)) y [q] (g+3) :=
      fun _ => ⟨_,r,nd,len,fun l m => List.mem_singleton.mpr (mark l m)⟩
    exact part.join (.single live e)
  rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
  · obtain ⟨v,b,path,nd,off,len,on,lt,_⟩ := hit
    obtain ⟨y,u,r,nu,_,lu,ym,less,dead⟩ := base P a (sub P ha) (g+3) (by omega)
      ⟨v,b,path,nd,off,len,on,lt⟩ _ _ (sub _ hx)
    refine ⟨_,_,r,nu,lu,ym,less,fun l m => ?_⟩
    have empty : T l = ∅ := subset_empty.mp ((sub l).trans_eq (dead l m))
    simp [ticket,empty,dead l m]
  obtain ⟨y,u,r,nu,_,lu,ym,less,dead⟩ := spare P a ha hit _ _ hx
  refine ⟨_,_,r,nu,lu,ym,less,fun l m => ?_⟩
  simp [ticket,(dead l m).2,(dead l m).1]

end OnlineReachabilityPreservers.Span
