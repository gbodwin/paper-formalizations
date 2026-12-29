import ReachabilityPreservers.Jump

namespace ReachabilityPreservers.Jump
open Finset
variable {α : Type*} [DecidableEq α]

def common (b : ℕ) : List (List α) → List α
  | [] => []
  | [x] => x
  | x :: y :: ys => meet b x (common b (y::ys))

theorem common_spec {b h : ℕ} {p : α → List α} (bound : h < 2^b)
    (xs : List (List α)) (ok : ∀ x ∈ xs, Valid p x ∧ x.length ≤ h) :
    Valid p (common b xs) ∧ (common b xs).length ≤ h ∧
      ∀ e, e ∈ common b xs ↔ xs ≠ [] ∧ ∀ x ∈ xs, e ∈ x := by
  induction xs with
  | nil => exact ⟨empty _,by simp [common],by simp [common]⟩
  | cons x l ih =>
    obtain ⟨a,u⟩ := ok x (by simp)
    cases l with
    | nil => exact ⟨a,u,by simp [common]⟩
    | cons y ys =>
      obtain ⟨c,v,m⟩ := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz))
      obtain ⟨t,r,s⟩ := meet_spec a c b (u.trans_lt bound) (v.trans_lt bound)
      rw [common]
      exact ⟨t,r.trans u,fun e => by rw [s,m]; simp⟩

open scoped Classical
variable {V : Type*} [DecidableEq V] {G P : Graph V} {s v : V} {rank : V → ℕ}

noncomputable def incoming (G : Graph V) (s v : V) : Graph V :=
  G.filter (fun f => f.2 = v ∧ Reach G s f.1)

theorem recurrence (e : V × V) :
    Requires G (s,v) e ↔ v ≠ s ∧ (incoming G s v).Nonempty ∧
      ∀ f ∈ incoming G s v, e = f ∨ Requires G (s,f.1) e := by
  constructor
  · intro r
    have ne : v ≠ s := by
      intro eq
      subst v
      exact r.2 .refl
    refine ⟨ne,?_,?_⟩
    · rcases r.1.cases_tail with eq|⟨u,h,he⟩
      · exact (ne eq).elim
      exact ⟨(u,v),mem_filter.mpr ⟨he,rfl,h⟩⟩
    · intro f hf
      obtain ⟨m,eq,h⟩ := mem_filter.mp hf
      by_cases t : e = f
      · exact .inl t
      refine .inr ⟨h,fun z => r.2 ?_⟩
      change Reach _ s v
      rw [← eq]
      exact z.tail (mem_erase.mpr ⟨Ne.symm t,m⟩)
  · rintro ⟨ne,⟨f,hf⟩,all⟩
    obtain ⟨m,eq,h⟩ := mem_filter.mp hf
    refine ⟨?_,fun u => ?_⟩
    · change Reach _ s v
      rw [← eq]
      exact h.tail m
    rcases u.cases_tail with t|⟨x,r,w⟩
    · exact ne t
    obtain ⟨z,l⟩ := mem_erase.mp w
    rcases all (x,v) (mem_filter.mpr ⟨l,rfl,liftReach (erase_subset _ _) r⟩) with t|t
    · exact z t.symm
    · exact t.2 r

/-- The value of a table entry in topological order. Each lower-ranked entry is
looked up once per incident arc by the implementation. -/
noncomputable def chain (G : Graph V) (s : V) (rank : V → ℕ) (b : ℕ)
    (v : V) : List (V × V) :=
  if v = s then [] else
  common b ((incoming G s v).toList.map fun f =>
    f :: (if _hr : rank f.1 < rank v then chain G s rank b f.1 else []))
termination_by rank v

theorem chain_spec {b : ℕ} (dag : Ranked G rank) (width : ∀ x, rank x < 2^b)
    (s v : V) :
    Valid (fun f : V × V => chain G s rank b f.1) (chain G s rank b v) ∧
    (chain G s rank b v).length ≤ rank v ∧
    ∀ e, e ∈ chain G s rank b v ↔ Requires G (s,v) e := by
  induction v using WellFounded.induction (measure rank).wf with
  | h v ih =>
    generalize eq : chain G s rank b v = L
    rw [chain] at eq
    subst L
    split
    next e =>
      refine ⟨empty _,by simp,fun f => ?_⟩
      rw [recurrence]; simp [e]
    next ne =>
      let path := fun f : V × V =>
        f :: (if _hr : rank f.1 < rank v then chain G s rank b f.1 else [])
      have lt (f) (hf : f ∈ incoming G s v) : rank f.1 < rank v := by
        obtain ⟨m,z,_⟩ := mem_filter.mp hf
        rw [← z]
        exact dag _ m
      have eq (f) (hf : f ∈ incoming G s v) :
          path f = f :: chain G s rank b f.1 := by simp [path,lt f hf]
      have data : ∀ x ∈ (incoming G s v).toList.map path,
          Valid (fun f : V × V => chain G s rank b f.1) x ∧ x.length ≤ rank v := by
        intro x hx
        obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
        have u := mem_toList.mp hf
        have t := lt f u
        rw [eq f u]
        obtain ⟨a,c,_⟩ := ih _ t
        exact ⟨push a rfl,Nat.succ_le_of_lt (c.trans_lt t)⟩
      obtain ⟨a,c,m⟩ := common_spec (width v) _ data
      refine ⟨a,c,fun e => ?_⟩
      apply (m e).trans
      rw [recurrence]
      simp only [List.map_eq_nil_iff,Finset.toList_eq_nil,← Finset.nonempty_iff_ne_empty,
        List.forall_mem_map,mem_toList,ne,ne_eq,not_false_eq_true,true_and]
      apply and_congr_right
      intro _
      refine forall_congr' fun f => forall_congr' fun hf => ?_
      rw [eq f hf,List.mem_cons,(ih _ (lt f hf)).2.2]

end ReachabilityPreservers.Jump
