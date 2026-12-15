import OnlineReachabilityPreservers.WillowAshScore

/-! A paired two-step route between distinct contacts must run back on the home path. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ash
open Finset Comparison HalfCrossing Crest Willow
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z w : Fin n}
variable {f : Score n p} {a b : Fin p} {u : Fin n}

theorem backwards (s : Sound rows) (q : Window src rows W f)
    (xa : x ∈ rows i) (za : z ∈ rows i) (ne : x ≠ z)
    (ia : i ≠ a) (ib : i ≠ b) (l : Paired src rows W f a x u)
    (r : Before rows b u z) : Before rows i z x := by
  rcases listBefore_total (paths := rows) (i := i) xa za ne with h|h
  · have ab : a ≠ b := by
      intro e
      subst b
      exact ne (s.2.2.1 ia xa l.1.1 za r.2.1)
    rcases lt_or_gt_of_ne ib with e|e
    · have start : Start rows a u x true := ⟨l.1,i,b,z,ia.symm,ab,.inl ⟨h,r,e⟩⟩
      exact (l.2.2.not_ge ((q.lo start).trans_eq l.2.1.symm)).elim
    exact (s.2.1 (by decide) (threeListBridge ab ia ib l.1 r h) e).elim
  exact h

/-- The outer step goes from z to w. The two backward routes
close the disjoint intervals [z,x] and [y,w] on the same home row. -/
def Nest (src rows : Family n p) (W : ℕ) (f : Score n p) (i : Fin p) (z x : Fin n) :=
  ∃ y w u v a b c d,
    Before rows i z x ∧ Before rows i y w ∧
    Paired src rows W f i x y ∧ Paired src rows W f i z w ∧
    f i z ≠ f i x ∧ f i x < block src W i z ∧
    i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ d < i ∧
    Paired src rows W f a x u ∧ Paired src rows W f b u z ∧
    Paired src rows W f c w v ∧ Paired src rows W f d v y

theorem Nest.mono {S T : Finset (Cell n p)}
    (e : Nest src (view src T) W f i z x) (s : Sound src) (sub : T ⊆ S) :
    Nest src (view src S) W f i z x := by
  obtain ⟨y,w,u,v,a,b,c,d,zx,yw,xy,zw,ne,lt,ia,ib,ic,di,xu,uz,wv,vy⟩ := e
  exact ⟨y,w,u,v,a,b,c,d,view_step s.1 sub zx,view_step s.1 sub yw,
    xy.down s sub,zw.down s sub,ne,lt,ia,ib,ic,di,
    xu.down s sub,uz.down s sub,wv.down s sub,vy.down s sub⟩

theorem Nest.contact {S : Finset (Cell n p)} (e : Nest src (view src S) W f i z x) :
    (i,x) ∈ S ∧ f i z ≠ f i x := by
  obtain ⟨_,_,_,_,_,_,_,_,zx,_,_,_,ne,_⟩ := e
  exact ⟨fiber_mem.mp (of_decide_eq_true (List.mem_filter.mp zx.2.1).2),ne⟩

end OnlineReachabilityPreservers.Ash
