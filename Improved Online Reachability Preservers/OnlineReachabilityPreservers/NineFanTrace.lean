import OnlineReachabilityPreservers.TerminalNineMaximum

/-! Under half exclusion through nine, a nine-step competitor with every arrival at the terminal early cannot revisit a vertex.
The record keeps the cut at a specified intermediate vertex. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NineFan
open Finset Detour TerminalCut TerminalNine Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p h t : ℕ} {rows part : Family n p} {i R S : Fin p} {v x u y : Fin n}
  {a b : List (Fin p)}

variable {G : Fin p → Fin n → Prop}

/-- A trace with its full row sequence and both parts at each cut. -/
private def Trace (rows : Family n p) (G : Fin p → Fin n → Prop)
    (x y : Fin n) (a : List (Fin p)) (f : ℕ → Fin n) :=
  f 0 = x ∧ f a.length = y ∧
  (∀ j (m : j < a.length), Before rows a[j] (f j) (f (j+1)) ∧ G a[j] (f (j+1))) ∧
  ∀ j ≤ a.length, Guarded rows G x (f j) (a.take j) ∧ Guarded rows G (f j) y (a.drop j)

private theorem prepend {f : ℕ → Fin n} (step : Before rows i x u ∧ G i u)
    (tail : Trace rows G u y a f) : Trace rows G x y (i::a) (fun j => Nat.casesOn j x f) := by
  obtain ⟨start,last,steps,parts⟩ := tail
  refine ⟨rfl,last,?_,?_⟩
  · rintro (_|j) hj
    · change Before rows i x (f 0) ∧ G i (f 0)
      rwa [start]
    exact steps j (by simpa using hj)
  rintro (_|j) hj
  · obtain ⟨_,r⟩ := parts 0 (Nat.zero_le _)
    rw [start] at r
    exact ⟨.nil _,.cons step r⟩
  obtain ⟨l,r⟩ := parts j (by simpa using hj)
  exact ⟨.cons step l,r⟩

private theorem traced (r : Guarded rows G x v a) : ∃ f, Trace rows G x v a f := by
  induction r with
  | nil =>
    refine ⟨fun _ => _,rfl,rfl,by simp,fun _ _ => ?_⟩
    simp only [List.take_nil,List.drop_nil]
    exact ⟨.nil _,.nil _⟩
  | cons step _ ih =>
    obtain ⟨f,hf⟩ := ih
    exact ⟨_,prepend step hf⟩

private theorem with_cut (first : Guarded rows G x u a) (step : Before rows i u y ∧ G i y)
    (last : Guarded rows G y v b) :
    ∃ f, Trace rows G x v (a ++ i::b) f ∧ f a.length = u ∧ f (a.length+1) = y := by
  induction first with
  | nil =>
    obtain ⟨f,h⟩ := traced last
    exact ⟨_,prepend step h,rfl,h.1⟩
  | cons start _ ih =>
    obtain ⟨f,hf,e,g⟩ := ih step
    exact ⟨_,prepend start hf,e,g⟩

private theorem distinct {f : ℕ → Fin n}
    (trace : Trace rows (fun j z => z = v → j < R) x v a f)
    (nd : (R :: a).Nodup) (river : Before rows R x v)
    (len : a.length = 9) (free : HalfBridgeFree (Before rows) 9)
    {j k : ℕ} (lt : j < k) (bound : k ≤ a.length) (eq : f j = f k) : False := by
  obtain ⟨away,one⟩ := List.nodup_cons.mp nd
  have left := (trace.2.2.2 j (by omega)).1
  rw [eq] at left
  have right := (trace.2.2.2 k bound).2
  have sub : (a.take j ++ a.drop k).Sublist a := by
    have sub := (List.drop_sublist_drop_left a lt.le).append_left (a.take j)
    rwa [List.take_append_drop] at sub
  have short : (a.take j ++ a.drop k).length + 1 ≤ 9 := by
    rw [List.length_append,List.length_take,List.length_drop]
    omega
  obtain ⟨d,small,B,e,early⟩ := (left.append right).bridge (one.sublist sub)
    (fun m => away (sub.subset m)) river short
  exact free small B (by rw [e]; exact early rfl)

/-- Preserve the label of every arc. In particular the fourth step can
be identified even if the graph has other paths between the endpoints. -/
theorem fixed (first : Guarded rows (fun j z => z = v → j < R) x u a)
    (step : Before rows i u y ∧ (y = v → i < R))
    (last : Guarded rows (fun j z => z = v → j < R) y v b)
    (nd : (R :: (a ++ i::b)).Nodup) (river : Before rows R x v)
    (len : (a ++ i::b).length = 9) (cut : a.length = 3) (free : HalfBridgeFree (Before rows) 9) :
    ∃ B : Bridge (Before rows) 8, B.river = R ∧ B.vertex 9 = v ∧ B.arc 8 < R ∧
      B.vertex 3 = u ∧ B.vertex 4 = y ∧
      ∀ j, B.arc j = (a ++ i::b)[j.val]'(by omega) := by
  obtain ⟨f,trace,mid,next⟩ := with_cut first step last
  rw [cut] at mid next
  have start := trace.1
  have stop : f 9 = v := len ▸ trace.2.1
  let label (j : Fin 9) : Fin (a ++ i::b).length := ⟨j.val,by omega⟩
  let B : Bridge (Before rows) 8 := {
    vertex := fun j => f j.val
    arc := fun j => (a ++ i::b).get (label j)
    river := R
    distinctVertices := by
      intro j k h
      rcases lt_trichotomy j.val k.val with lt|eq|gt
      · exact (distinct trace nd river len free lt (by omega) h).elim
      · exact Fin.ext eq
      exact (distinct trace nd river len free gt (by omega) h.symm).elim
    distinctArcs := fun j k h => Fin.ext (congrArg (fun k : Fin (a ++ i::b).length => k.val)
      ((List.nodup_cons.mp nd).2.get_inj_iff.mp h))
    river_ne_arc := fun j e => (List.nodup_cons.mp nd).1 (e.symm ▸ List.get_mem _ (label j))
    riverStep := by change Before rows R (f 0) (f 9); rwa [start,stop]
    arcStep := fun j => (trace.2.2.1 j.val (by omega)).1
  }
  exact ⟨B,rfl,stop,(trace.2.2.1 8 (by omega)).2 stop,mid,next,fun _ => rfl⟩

end OnlineReachabilityPreservers.NineFan
