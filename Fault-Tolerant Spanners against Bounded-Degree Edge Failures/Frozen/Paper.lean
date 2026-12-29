prelude
import Bounds
import Init.Data.AC
/-! Two boundary checks for §5.3. -/
namespace Paper
open JointCover Fabric Pad

variable {J V E : Type} [DecidableEq E] {phys : E → V × V}
    {F H : List E} {js : List J} {Fj Hj : J → List E} {q c d d' L : Nat}

/-- Direct repair of Observation 5.7. Congestion is controlled by physical
edge overlap, with no requirement about cluster membership of transit vertices. -/
theorem edge_overlap (sub : ∀ j ∈ js, ∀ a ∈ Hj j, a ∈ H)
    (cover : ∀ e ∈ F, ∃ j ∈ js, e ∈ Fj j)
    (bound : ∀ a, mass js (fun j => if a ∈ Hj j then 1 else 0) ≤ q)
    (localRoutes : ∀ j ∈ js, ∃ p, Routes phys phys (Fj j) (Hj j) d L c p)
    (hle : d' ≤ d) :
    ∃ p, Routes phys phys F H d' L (q*c) p := by
  classical
  have h : ∀ j, ∃ p, j ∈ js → Routes phys phys (Fj j) (Hj j) d L c p := by
    intro j
    by_cases hj : j ∈ js
    · obtain ⟨p,hp⟩ := localRoutes j hj
      exact ⟨p,fun _ => hp⟩
    · exact ⟨[],fun he => False.elim (hj he)⟩
  obtain ⟨ps,hr⟩ := Classical.skolem.mp h
  refine ⟨js.flatMap ps,?_,?_,?_⟩
  · intro job hj
    obtain ⟨j,hj,hp⟩ := List.mem_flatMap.mp hj
    obtain ⟨ht,hl,hs⟩ := (hr j hj).1 job hp
    exact ⟨ht,hl,fun a ha => sub j hj a (hs a ha)⟩
  · intro e he
    obtain ⟨j,hj,hf⟩ := cover e he
    rw [mjoin]
    exact Nat.le_trans hle (Nat.le_trans ((hr j hj).2.1 e hf)
      (summand hj (fun z => mass (ps z) (fun job => hit e job.1))))
  · intro a
    have eq : used (js.flatMap ps) = js.flatMap (fun j => used (ps j)) := List.flatMap_assoc
    rw [eq,mjoin]
    apply Nat.le_trans _ (Nat.mul_le_mul_right c (bound a))
    rw [← mscale]
    apply mono
    intro j hj
    by_cases ha : a ∈ Hj j
    · simpa [ha] using (hr j hj).2.2 a
    · calc
        _ ≤ mass (used (ps j)) (fun _ => 0) := by
          apply mono
          intro b hb
          obtain ⟨job,hjob,hb⟩ := List.mem_flatMap.mp hb
          have hmem := ((hr j hj).1 job hjob).2.2 b hb
          have hne : b ≠ a := fun he => ha (he ▸ hmem)
          simp [hit,hne]
        _ ≤ _ := by simp [mconst]

variable [DecidableEq V] {h W C : Nat}

/-- A demand is a list of distinct names carrying pairs. Repeated pairs are allowed. -/
def OffDiagonal (phys : E → V × V) (G : List E) (h W L C : Nat) : Prop :=
  ∀ (A : Type) (g : A → V × V) (D : List A), D.Nodup →
    (∀ a ∈ D, (g a).1 ≠ (g a).2) → (∀ a ∈ D, AtMost phys G h (g a)) →
    (∀ v, load g D v ≤ W) → ∃ b, Embeds g phys D G L C b

omit [DecidableEq V] [DecidableEq E] in
theorem filtered_paths {A : Type} (D : List A) (keep : A → Bool) (b : A → List E) :
    D.flatMap (fun a => if keep a then b a else []) = (D.filter keep).flatMap b := by
  induction D with
  | nil => rfl
  | cons a D ih =>
    rw [List.flatMap_cons,ih,List.filter_cons]
    split <;> simp

theorem allow_loops (host : OffDiagonal phys H h W L C) : AllShort phys H h W L C := by
  intro A g D hn hshort hload
  let keep := fun a => decide ((g a).1 ≠ (g a).2)
  have hc : ∀ v, load g (D.filter keep) v ≤ W :=
    fun v => Nat.le_trans (filter_mass D keep _) (hload v)
  obtain ⟨b,hp,hc'⟩ := host A g (D.filter keep) (hn.filter _)
    (fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2)
    (fun a ha => hshort a (List.mem_filter.mp ha).1) hc
  refine ⟨fun a => if keep a then b a else [],?_,?_⟩
  · intro a ha
    change Connects phys H L (g a) (if keep a then b a else [])
    split
    next hk => exact hp a (List.mem_filter.mpr ⟨ha,hk⟩)
    next hk =>
      have he : (g a).1 = (g a).2 := by simpa [keep] using hk
      exact ⟨by rw [he]; exact .stay _,Nat.zero_le _,by simp⟩
  · rw [filtered_paths]
    exact hc'
end Paper


namespace Paper
open JointCover Bounds
variable {q f m u C h L : Nat}

/-- Regime in which the host budget has the paper's 1/(2u) exponent,
with m an upper integer twentieth-u root of the vertex count. -/
theorem budget_fit (hf : 1 ≤ f) (hq : q ≤ 5*u*m^4)
    (hc : C*cost u ≤ m^3) (ht : 200*u^2 ≤ m^2) :
    budget q f m u C ≤ f*m^10 := by
  have htarget : target f m u C ≤ f*m^4 := by
    apply Nat.max_le.mpr
    refine ⟨Nat.le_mul_of_pos_left _ hf,Nat.mul_le_mul_left _ ?_⟩
    unfold demand
    exact Nat.le_trans (Nat.mul_le_mul_left m hc) (Nat.le_of_eq (by
      rw [Nat.mul_comm m (m^3),← Nat.pow_succ]))
  have htwice := Nat.mul_le_mul_right 2 htarget
  unfold Bounds.budget depth
  apply Nat.le_trans (Nat.mul_le_mul hq (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_left (5*u) (Nat.add_le_add htwice htwice))))
  rw [← Nat.two_mul]
  calc
    _ = 200*u^2*(f*(m^4*m^4)) := by
      rw [Nat.pow_two,show 200 = 5*2*5*2*2 by decide]
      ac_rfl
    _ ≤ m^2*(f*(m^4*m^4)) := Nat.mul_le_mul_right _ ht
    _ = _ := by
      rw [← Nat.pow_add,Nat.mul_left_comm,← Nat.pow_add]

theorem section_five {J V E : Type} [DecidableEq J] [DecidableEq V] [DecidableEq E]
    {phys : E → V × V} {G : List E} {vs : List V} {js : List J} {ts : J → List V}
    (K : List E) (hv : ∀ v, v ∈ vs) (inj : ∀ e e', phys e = phys e' → e = e')
    (geo : Neighborhood phys G js ts q h) (host : OffDiagonal phys G h (f*m^10) L C)
    (hm : 1 < m) (hsize : vs.length ≤ m^(20*u))
    (hf : 1 ≤ f) (hq : q ≤ 5*u*m^4)
    (hc : C*cost u ≤ m^3) (ht : 200*u^2 ≤ m^2)
    (hp : 0 < C*cost u) (hl : 1 ≤ 2*depth u*L) :
    ∃ H : List E, H.length ≤ K.length + vs.length*(f*m^10)*L ∧
      FaultSpanner phys (K ++ G) H f ((2*depth u*L)^(40*u+2)) := by
  have hb := budget_fit hf hq hc ht
  obtain ⟨H,hs,hr⟩ := calibrated_finite K hv inj geo (allow_loops host) hm hsize hb hf hp hl
  exact ⟨H,Nat.le_trans hs (Nat.add_le_add_left
    (Nat.mul_le_mul_right L (Nat.mul_le_mul_left _ hb)) _),hr⟩
end Paper

