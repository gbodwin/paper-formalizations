import OnlineReachabilityPreservers.FanReserve

/-! One selection works even if a different small set of rows must be
avoided for each cycle. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq I] [DecidableEq V] {h t : ℕ}

theorem fan_layer [Fintype I] [Fintype V] (rows : I → List V)
    (ss : ∀ i, (rows i).Nodup) (pos : 0 < h) (many : 0 < t) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ (4*(h*t))^2*∑ i, (kept i).length ∧
      ∀ P v, v ∈ kept P → ∀ (allowed : I → Prop) (F : Finset I), F.card < t →
        GuardLayer rows kept h (fun j z => j ∉ F ∧ (z = v → allowed j)) := by
  classical
  choose R S apart off size cap pick using fun i x => reserve_many rows i x h t {i}
  have positive := Nat.mul_pos pos many
  obtain ⟨mid,part,first,dead⟩ := cut_incidence Prod.fst ss positive (fun a => R a.1 a.2)
    (fun a => disjoint_singleton_right.mp (apart _ _)) (fun _ => size _ _)
  have simple (j) := (part j).nodup (ss j)
  obtain ⟨kept,inside,second,avoid⟩ := cut_incidence Prod.snd simple positive (fun a => S a.1 a.2)
    (fun _ => off _ _) (fun _ => cap _ _)
  have sub (i) := (inside i).trans (part i)
  refine ⟨kept,sub,?_,?_⟩
  · rw [sq,mul_assoc]
    exact first.trans (Nat.mul_le_mul_left _ second)
  intro P v on allowed F small i x y a step around nd diff short good
  have live (j) (m : j ∈ R i y) : kept j = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    exact dead i y ((inside i).subset step.2.1) j z ((inside j).subset hz) m
  have clean (j) (m : j ∈ a) : j ∉ ({i} : Finset I) ∧ j ∉ R i y := by
    obtain ⟨z,hz⟩ := around.active m
    refine ⟨fun e => diff ((mem_singleton.mp e) ▸ m),fun h => ?_⟩
    simp [live j h] at hz
  have hx := (sub i).subset step.1
  obtain ⟨u,b,hit,le,one,limited,labels,trail⟩ :=
    pick i y hx (around.lift ss sub) nd short clean F small
  let G (j : I) (z : V) := j ∉ F ∧ (z = v → allowed j)
  have reverse : Guarded rows G y u b := by
    refine (trail.restrict_rows (fun j => j ∉ F) (fun j m => (labels j m).2)).mono
      (fun _ _ _ e => e) ?_
    intro j z hz
    refine ⟨hz.1,?_⟩
    rintro rfl
    exact (avoid i y step.2.1 P z on hz.2).elim
  rcases le.eq_or_lt with e|lt
  · have eq := (List.idxOf_inj hit).mp e
    rw [eq] at reverse
    exact ⟨_,reverse,one,by omega,fun j m => Or.inr (live j (labels j m).1)⟩
  have last : Guarded rows G u x [i] :=
    .cons ⟨⟨hit,hx,lt⟩,good x⟩ (.nil _)
  have no : i ∉ b := fun m => disjoint_singleton_right.mp (apart i y) (labels i m).1
  refine ⟨_,reverse.append last,List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨no,one⟩),
    by simp [limited],?_⟩
  intro j m
  rcases List.mem_append.mp m with old|eq
  · exact Or.inr (live j (labels j old).1)
  exact Or.inl (List.mem_singleton.mp eq)

theorem fan_layers [Fintype I] [Fintype V] (rows : I → List V)
    (ss : ∀ i, (rows i).Nodup) (pos : 0 < h) (many : 0 < t) (l : ℕ) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ ((4*(h*t))^2)^l*∑ i, (kept i).length ∧
      ∀ P v, v ∈ kept P → ∀ (allowed : I → Prop) (F : Finset I), F.card < t →
        GuardReverses rows kept h l (fun j z => j ∉ F ∧ (z = v → allowed j)) := by
  induction l generalizing rows with
  | zero =>
    refine ⟨rows,fun _ => List.Sublist.refl _,by simp,?_⟩
    intro P v on allowed F small x y a b r _ _ _ empty _
    cases r with
    | nil => exact ⟨[],.nil _,by simp,by simp,by simp⟩
    | cons => simp at empty
  | succ t ih =>
    obtain ⟨mid,part,first,cut⟩ := fan_layer rows ss pos many
    obtain ⟨out,sub,next,prev⟩ := ih mid (fun i => (part i).nodup (ss i))
    refine ⟨out,fun i => (sub i).trans (part i),?_,?_⟩
    · rw [pow_succ',mul_assoc]
      exact first.trans (Nat.mul_le_mul_left _ next)
    intro P v on allowed F small
    exact (cut P v ((sub P).subset on) allowed F small).extend (prev P v on allowed F small) ss part sub

end OnlineReachabilityPreservers.Detour
