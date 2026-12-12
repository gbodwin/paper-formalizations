import OnlineReachabilityPreservers.SpliceShort

/-! Even if the endpoint parent occurs inside the route, each of the two
outer portions must move forward on that parent. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Splice
local notation "Before" => SourceAudit.BeforeIn
variable {I J V : Type*} [DecidableEq V] {rows : I → List V}
  {pieces : J → List V} {parent : J → I} {h : ℕ}

theorem blocked (safe : Safe rows pieces parent h)
    (pass : ∀ ⦃i x y⦄, Before pieces i x y → Before rows (parent i) x y)
    {i j x y c} (ne : i ≠ j) (same : parent i = parent j)
    (l : x ∈ pieces i) (w : y ∈ pieces j) (walk : Route pieces x y c)
    (nd : c.Nodup) (size : c.length ≤ h) (oi : i ∉ c) (oj : j ∉ c)
    (rev : Before rows (parent i) y x) : False := by
  obtain ⟨b,t,simple,short⟩ := compress safe pass walk nd size
  by_cases again : parent i ∈ b
  · obtain ⟨a,d,rfl⟩ := List.mem_iff_append.mp again
    obtain ⟨u,v,pre,⟨k,m,ek,on⟩,next,⟨q,mq,eq,vq⟩,tail⟩ := t.cut
    have rot := List.nodup_cons.mp (List.nodup_append_comm.mp simple)
    rw [List.length_append,List.length_cons] at short
    have first := safe.forward rfl ek (fun e => oi (e ▸ m)) l on rev.2.1 next.1 pre
      (List.nodup_append.mp rot.2).2.1 (fun hit => rot.1 (List.mem_append.mpr (.inr hit))) (by omega)
    have last := safe.forward eq same.symm (fun e => oj (e ▸ mq)) vq w next.2.1 rev.1 tail.route
      (List.nodup_append.mp rot.2).1 (fun hit => rot.1 (List.mem_append.mpr (.inl hit))) (by omega)
    exact (not_lt_of_ge (first.trans (next.2.2.le.trans last))) rev.2.2
  exact ne (safe same l w rev t.route simple again (short.trans size))

theorem interval (safe : Safe rows pieces parent h)
    (pass : ∀ ⦃i x y⦄, Before pieces i x y → Before rows (parent i) x y)
    {d} (b : Bridge (Before pieces) d) {i j} {s t : Fin (d+2)}
    (ne : i ≠ j) (same : parent i = parent j)
    (l : b.vertex s ∈ pieces i) (w : b.vertex t ∈ pieces j)
    (order : s < t) (size : t.val-s.val ≤ h)
    (out : ∀ q : Fin (d+1), s.val ≤ q.val → q.val < t.val → i ≠ b.arc q ∧ j ≠ b.arc q)
    (rev : Before rows (parent i) (b.vertex t) (b.vertex s)) : False := by
  let n := t.val-s.val
  let atV (q : Fin (n+1)) : Fin (d+2) := ⟨s.val+q.val,by unfold n at q; omega⟩
  let atA (q : Fin n) : Fin (d+1) := ⟨s.val+q.val,by unfold n at q; omega⟩
  have step (q : Fin n) : Before pieces (b.arc (atA q)) (b.vertex (atV q.castSucc))
      (b.vertex (atV q.succ)) := b.arcStep (atA q)
  have path := Route.of_fin (b.vertex ∘ atV) (b.arc ∘ atA) step
  have start : atV 0 = s := Fin.ext (by simp [atV])
  have stop : atV (Fin.last n) = t := Fin.ext (by simp [atV,n]; omega)
  simp only [Function.comp_apply,start,stop] at path
  have inj : Function.Injective atA := fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  have off (q : Fin n) := out (atA q) (by simp [atA]) (by
    change s.val+q.val < t.val
    unfold n at q
    omega)
  apply blocked safe pass ne same l w path (List.nodup_ofFn.mpr (b.distinctArcs.comp inj))
    (by rw [List.length_ofFn]; exact size) _ _ rev
  · intro hit
    obtain ⟨q,e⟩ := List.mem_ofFn.mp hit
    exact (off q).1 e.symm
  intro hit
  obtain ⟨q,e⟩ := List.mem_ofFn.mp hit
  exact (off q).2 e.symm

end OnlineReachabilityPreservers.Detour.Splice
