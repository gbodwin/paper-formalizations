import OnlineReachabilityPreservers.ArcLater

/-! A return of length at most two may be extended on its own row.
Every arrival at a later successor must then be on an earlier row. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Arc
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [DecidableEq V] {rows : I → List V}
  {i j : I} {x y z w : V} {f : I → Fin 2}

def Reverse (rows : I → List V) (f : I → Fin 2) (i : I) (x y : V) :=
  ∃ t a, t ∈ rows i ∧ (t = x ∨ Before rows i t x) ∧ Route rows y t a ∧
    a.Nodup ∧ a.length ≤ 2 ∧ (∀ b ∈ a, f b = 0)

omit [LinearOrder I] in
theorem Reverse.inward (r : Reverse rows f i x y) (xw : Before rows i x w) :
    Reverse rows f i w y := by
  obtain ⟨t,a,m,h,rest⟩ := r
  refine ⟨t,a,m,.inr ?_,rest⟩
  rcases h with rfl|tx
  · exact xw
  exact ⟨m,xw.2.1,lt_trans tx.2.2 xw.2.2⟩

private theorem guard (free : HalfBridgeFree (Before rows) 6)
    (yz : Before rows j y z) (on : f j = 1) {t a}
    (ret : Route rows y t a) (endOff : t ≠ z) (small : a.length ≤ 2)
    (dead : ∀ b ∈ a, f b = 0) :
    Guarded rows (fun b v => v = z → b < j) y t a := by
  cases ret with
  | nil => exact .nil _
  | @cons c _ u _ l yu rest =>
    have diff : c ≠ j := by
      rintro rfl
      have := dead c (by simp)
      omega
    have uz : u ≠ z := by
      rintro rfl
      exact no_parallel_list_steps free (by decide) diff yu yz
    refine .cons ⟨yu,fun e => (uz e).elim⟩ ?_
    cases rest with
    | nil => exact .nil _
    | cons uv tail =>
      cases tail with
      | nil => exact .cons ⟨uv,fun e => (endOff e).elim⟩ (.nil _)
      | cons => simp at small

theorem back (free : HalfBridgeFree (Before rows) 6)
    (rev : Reverse rows f i x y) (live : f i = 1) (on : f j = 1)
    (clear : Clear rows i j y) (yz : Before rows j y z) (mem : x ∈ rows i) :
    ∃ l, Guarded rows (fun b v => v = z → b < j) y x l ∧ l.Nodup ∧
      l.length ≤ 3 ∧ ∀ b ∈ l, b = i ∨ f b = 0 := by
  obtain ⟨t,a,m,h,ret,nd,short,dead⟩ := rev
  have off : t ≠ z := by rintro rfl; exact clear yz m
  have g := guard free yz on ret off short dead
  rcases h with rfl|tx
  · exact ⟨a,g,nd,by omega,fun b hit => .inr (dead b hit)⟩
  have xz : x ≠ z := by rintro rfl; exact clear yz mem
  have out : i ∉ a := fun hit => by have := dead i hit; omega
  refine ⟨a++[i],g.append (.cons ⟨tx,fun e => (xz e).elim⟩ (.nil _)),
    List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨out,nd⟩),by rw [List.length_append,List.length_singleton]; omega,?_⟩
  intro b hit
  simp only [List.mem_append,List.mem_singleton] at hit
  exact hit.symm.imp_right (dead b)

end OnlineReachabilityPreservers.Detour.Arc
