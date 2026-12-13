import OnlineReachabilityPreservers.OrderedReserve

/-! A trace carries two reserve labels and one label per active row.
Prefixes avoid a prescribed terminal and the last step arrives early. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OrderedExpansion
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k W : ℕ} {rows mid kept : Fin p → List (Fin n)}
  {i j a b c d : Fin p} {x y z t u v : Fin n}
variable {l r : ℕ} {F H : List ℕ}

def code (mid kept : Fin p → List (Fin n)) (i : Fin p) :=
  if kept i ≠ [] then i.val+2 else if mid i ≠ [] then 1 else 0

def Trail (rows mid kept : Fin p → List (Fin n)) (t x y : Fin n) (F : List ℕ) (l : ℕ) :=
  F.Nodup → ∃ a, Guarded rows (fun _ z => z ≠ t) x y a ∧ a.Nodup ∧ a.length ≤ l ∧
    ∀ j ∈ a, code mid kept j ∈ F

theorem Trail.join (left : Trail rows mid kept t x y F l)
    (right : Trail rows mid kept t y z H r) :
    Trail rows mid kept t x z (F++H) (l+r) := by
  intro nd
  obtain ⟨lb,rc,diff⟩ := List.nodup_append.mp nd
  obtain ⟨a,ra,na,la,ma⟩ := left lb
  obtain ⟨u,ru,nu,lu,mu⟩ := right rc
  refine ⟨_,ra.append ru,List.nodup_append.mpr ⟨na,nu,?_⟩,by simp only [List.length_append]; omega,?_⟩
  · rintro j hj l hl rfl
    exact diff _ (ma _ hj) _ (mu _ hl) rfl
  intro j m
  exact List.mem_append.mpr ((List.mem_append.mp m).imp (ma j) (mu j))

structure Base (rows kept : Fin p → List (Fin n)) (k : ℕ) : Prop where
  lift : ∀ ⦃i x y⦄, Before kept i x y → Before rows i x y
  one : HalfCrossing.Unique kept
  cycle : NoCycle kept 2
  free : HalfBridgeFree (Before rows) k

theorem active (on : x ∈ kept i) : code mid kept i = i.val+2 := by
  have live : kept i ≠ [] := by rintro eq; rw [eq] at on; contradiction
  simp [code,live]

theorem Base.go (base : Base rows kept k) (e : Before kept i x y) (off : y ≠ t) :
    Trail rows mid kept t x y [i.val+2] 1 := by
  intro _
  exact ⟨[i],.cons ⟨base.lift e,off⟩ (.nil _),by simp,le_rfl,by simp [active (mid := mid) e.1]⟩

theorem Trail.clash (path : Trail rows mid kept t x y F l) (base : Base rows kept k)
    (finish : Before kept j y t) (river : Before kept i x t) (early : j < i)
    (small : l+2 ≤ k) (ok : ((i.val+2) :: (j.val+2) :: F).Nodup) : False := by
  obtain ⟨out,nd⟩ := List.nodup_cons.mp ok
  obtain ⟨avoid,simple⟩ := List.nodup_cons.mp nd
  obtain ⟨a,walk,clean,len,labels⟩ := path simple
  have off : i ∉ a := fun mem => out (List.mem_cons_of_mem _ (by
    have h := labels i mem
    rwa [active river.1] at h))
  have last : j ∉ a := fun mem => by
    have h := labels j mem
    rw [active finish.1] at h
    exact avoid h
  let G (q : Fin p) (w : Fin n) := w = t → q < i
  have left : Guarded rows G x y a :=
    walk.mono (fun _ _ _ e => e) (fun _ _ ne eq => (ne eq).elim)
  have right : Guarded rows G y t [j] := .cons ⟨base.lift finish,fun _ => early⟩ (.nil _)
  have na : (a ++ [j]).Nodup := List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨last,clean⟩)
  obtain ⟨d,le,b,id,final⟩ := (left.append right).bridge na (by simp [off,early.ne'])
    (base.lift river) (by simp only [List.length_append,List.length_singleton]; omega :
      (a ++ [j]).length+1 ≤ k)
  exact base.free le b (by rw [id]; exact final rfl)

end OnlineReachabilityPreservers.OrderedExpansion
