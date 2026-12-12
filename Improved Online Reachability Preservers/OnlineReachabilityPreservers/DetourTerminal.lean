import OnlineReachabilityPreservers.DetourReverse

/-! Reserve the arrival vertices of reverse routes as well as their rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V} {h : ℕ}

/-- Start after the last visit to w if it occurs, keeping the original
start otherwise. The reserved set does not include w. -/
private theorem after_last {x y : V} {a : List I} (r : Route rows x y a) (w : V) :
    ∃ u b, ∃ S : Finset V, (u = x ∨ u = w) ∧ b.Sublist a ∧ w ∉ S ∧ S.card ≤ b.length ∧
      Guarded rows (fun _ v => v ∈ S) u y b := by
  induction r with
  | nil x => exact ⟨x,[],∅,Or.inl rfl,List.Sublist.refl _,by simp,by simp,.nil _⟩
  | @cons i x y z a step tail ih =>
    obtain ⟨u,b,S,which,part,off,bound,trail⟩ := ih
    by_cases eq : u = w
    · exact ⟨u,b,S,Or.inr eq,part.cons i,off,bound,trail⟩
    obtain rfl := which.resolve_right eq
    refine ⟨x,i::b,insert u S,Or.inl rfl,part.cons_cons i,by simp [off,Ne.symm eq],?_,?_⟩
    · exact (card_insert_le ..).trans (Nat.succ_le_succ bound)
    · exact .cons ⟨step,mem_insert_self ..⟩
        (trail.mono (fun _ _ _ e => e) (fun _ _ m => mem_insert_of_mem m))

theorem Route.reserve_vertices {x y : V} {a : List I} (r : Route rows x y a) :
    ∃ b, ∃ S : Finset V, b.Sublist a ∧ x ∉ S ∧ S.card ≤ a.length ∧
      Guarded rows (fun _ v => v ∈ S) x y b := by
  obtain ⟨u,b,S,which,part,off,bound,trail⟩ := after_last r x
  have e := which.elim id id
  exact ⟨b,S,part,off,bound.trans part.length_le,e ▸ trail⟩

/-- Restrict rows and vertices in succession. For any vertex still
present, the only possible arrival there on the detour is on its own row. -/
theorem terminal_layer [Fintype I] [Fintype V] (rows : I → List V)
    (ss : ∀ i, (rows i).Nodup) (pos : 0 < h) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ (4*h)^2*∑ i, (kept i).length ∧
      ∀ P v, v ∈ kept P → ∀ allowed : I → Prop,
        GuardLayer rows kept h (fun j z => z = v → allowed j) := by
  classical
  obtain ⟨mid,part,first,land,labels,routes,len,spec⟩ := reserve rows ss pos
  choose b S sub apart size trail using fun i x => (routes i x).reserve_vertices
  have simple (j) := (part j).nodup (ss j)
  obtain ⟨kept,inside,second,avoid⟩ :=
    cut_incidence Prod.snd simple pos (fun a => S a.1 a.2)
      (fun a => apart _ _) (fun a => (size _ _).trans (len _ _))
  refine ⟨kept,fun j => (inside j).trans (part j),?_,?_⟩
  · rw [sq,mul_assoc]
    exact first.trans (Nat.mul_le_mul_left _ second)
  intro P v on allowed i x y a step around nd off short good
  have xy : Before mid i x y := listBefore_of_sublist (simple i) (inside i) step
  obtain ⟨hit,le,one,excluded,small,dead⟩ := spec xy (around.lift simple inside) nd off short
  let G (j : I) (z : V) := z = v → allowed j
  have reverse : Guarded rows G y (land i y) (b i y) := by
    refine (trail i y).mono (fun _ _ _ e => e) ?_
    intro j z hz eq
    subst z
    exact (avoid i y step.2.1 P v on hz).elim
  have live (j) (m : j ∈ b i y) : kept j = [] := by
    have e := dead j ((sub i y).subset m)
    have l := (inside j).length_le
    rw [e,List.length_nil] at l
    exact List.length_eq_zero_iff.mp (by omega)
  have nodup := one.sublist (sub i y)
  have limited := (sub i y).length_le.trans small
  have hx := (part i).subset xy.1
  rcases le.eq_or_lt with e|lt
  · have eq := (List.idxOf_inj hit).mp e
    rw [eq] at reverse
    exact ⟨_,reverse,nodup,by omega,fun j m => Or.inr (live j m)⟩
  have last : Guarded rows G (land i y) x [i] :=
    .cons ⟨⟨hit,hx,lt⟩,good x⟩ (.nil _)
  have no : i ∉ b i y := fun m => excluded ((sub i y).subset m)
  refine ⟨_,reverse.append last,List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨no,nodup⟩),
    by simp [limited],?_⟩
  intro j m
  rcases List.mem_append.mp m with old|eq
  · exact Or.inr (live j old)
  exact Or.inl (List.mem_singleton.mp eq)

theorem terminal_layers [Fintype I] [Fintype V] (rows : I → List V)
    (ss : ∀ i, (rows i).Nodup) (pos : 0 < h) (t : ℕ) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ ((4*h)^2)^t*∑ i, (kept i).length ∧
      ∀ P v, v ∈ kept P → ∀ allowed : I → Prop,
        GuardReverses rows kept h t (fun j z => z = v → allowed j) := by
  induction t generalizing rows with
  | zero =>
    refine ⟨rows,fun _ => List.Sublist.refl _,by simp,?_⟩
    intro P v on allowed x y a b r _ _ _ empty _
    cases r with
    | nil => exact ⟨[],.nil _,by simp,by simp,by simp⟩
    | cons => simp at empty
  | succ t ih =>
    obtain ⟨mid,part,first,cut⟩ := terminal_layer rows ss pos
    obtain ⟨out,sub,next,prev⟩ := ih mid (fun i => (part i).nodup (ss i))
    refine ⟨out,fun i => (sub i).trans (part i),?_,?_⟩
    · rw [pow_succ',mul_assoc]
      exact first.trans (Nat.mul_le_mul_left _ next)
    intro P v on allowed
    exact (cut P v ((sub P).subset on) allowed).extend (prev P v on allowed) ss part sub

end OnlineReachabilityPreservers.Detour
