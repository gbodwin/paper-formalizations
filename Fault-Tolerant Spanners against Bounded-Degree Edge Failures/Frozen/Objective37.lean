prelude
import Simple37
namespace Twin
open JointCover Host Fabric Flow36

variable {I : Type} {C U : I → Nat} {l : List I} {goal gain : Nat}

/-- A real-free statement of the common-scale objective. For a nonzero goal it
says goal/gain fits every arc. It does not require any scalar from the solver. -/
def Reach (l : List I) (C U : I → Nat) (goal gain : Nat) :=
  (gain = 0 → goal = 0) ∧ ∀ i ∈ l, goal * U i ≤ gain * C i

theorem rational_iff :
    Reach l C U goal gain ↔ ∃ r : Rate, 0 < r.den ∧ (∀ i ∈ l, fits C U r i) ∧
      goal * r.den ≤ gain * r.num := by
  constructor
  · rintro ⟨hz,h⟩
    by_cases hg : gain = 0
    · exact ⟨⟨0,1⟩,by decide,fun _ _ => by simp [fits],by simp [hz hg]⟩
    · refine ⟨⟨goal,gain⟩,Nat.pos_of_ne_zero hg,?_,Nat.le_of_eq (Nat.mul_comm _ _)⟩
      exact fun i hi => Nat.le_trans (h i hi) (Nat.le_of_eq (Nat.mul_comm _ _))
  · rintro ⟨r,hd,hf,h⟩
    refine ⟨?_,?_⟩
    · intro hz
      rw [hz,Nat.zero_mul] at h
      have := Nat.le_mul_of_pos_right goal hd
      omega
    intro i hi
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      _ = goal*r.den*U i := by ac_rfl
      _ ≤ gain*r.num*U i := Nat.mul_le_mul_right _ h
      _ = gain*(r.num*U i) := by ac_rfl
      _ ≤ gain*(C i*r.den) := Nat.mul_le_mul_left _ (hf i hi)
      _ = _ := by ac_rfl

variable {V A E : Type} [DecidableEq A] [DecidableEq E]
  {g : A → V × V} {phys : E → V × V} {G : List E} {xs : List A}
  {L c K B : Nat} {D : A → Nat} {P : Twin.Plan A E}
  {R : Key A → Nat} {T : Key A → Table V (Edge E)}

/-- Compare with any feasible family of simple directed columns with rational
weights. K represents reciprocal error. -/
def Approx (g : A → V × V) (phys : E → V × V) (xs : List A) (G : List E)
    (D : A → Nat) (L c K : Nat) (R : Key A → Nat) (T : Key A → Table V (Edge E)) :=
  ∀ (Q : Twin.Plan A E) (d : Nat), Legal g phys xs G L Q → Simple g phys xs Q →
    Feasible xs G D c Q ⟨1,d⟩ →
      Reach (arcs xs G) (cap D c) (meter xs R T)
        ((K-1)*score xs Q) (K*paired xs R*d)

def scale (xs : List A) (G : List E) (D : A → Nat) (c : Nat)
    (R : Key A → Nat) (T : Key A → Table V (Edge E)) :=
  best (cap D c) (meter xs R T) (arcs xs G)

omit [DecidableEq A] in
theorem positive (h : 0 < paired xs R) :
    ∃ u ∈ arcs xs G, 0 < meter xs R T u := by
  apply Classical.byContradiction
  intro no
  have zero (k : Key A) (hk : k.1 ∈ xs) : R k = 0 :=
    Nat.eq_zero_of_not_pos (fun hp => no ⟨.inl k,stub_mem.mpr hk,hp⟩)
  unfold paired at h
  rw [list_congr (g := fun _ => 0) (fun a ha => by rw [zero (a,false) ha,zero (a,true) ha]),mconst] at h
  omega

theorem lower (nd : xs.Nodup) (ap : Approx g phys xs G D L c K R T)
    {F : A → Bag E} (full : Full g phys xs G D L c B F) :
    let r := scale xs G D c R T
    (K-1)*(mass xs D * (2*r.den)) ≤ K*(r.num*paired xs R) := by
  obtain ⟨Q,leg,simpQ,hq,eq⟩ := simplify (opposite full) (saturated nd full)
  have cert := ap Q B leg simpQ hq
  rw [eq,doubleValue full] at cert
  let r := scale xs G D c R T
  have claim : (K-1)*(2*mass xs D*B)*r.den ≤ (K*paired xs R*B)*r.num := by
    by_cases hh : 0 < paired xs R
    · exact reaches (maxRate _ _ _) (positive hh) cert.2
    · rw [cert.1 (by rw [Nat.eq_zero_of_not_pos hh];simp),Nat.zero_mul]
      exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_right _ full.den
  exact Nat.le_trans (Nat.le_of_eq (by dsimp only [r];ac_rfl))
    (Nat.le_trans claim (Nat.le_of_eq (by dsimp only [r];ac_rfl)))

variable [DecidableEq V]
theorem data
    (nd : xs.Nodup) (active : ∀ a ∈ xs, 0 < D a)
    (flows : ∀ k : Key A, k.1 ∈ xs →
      Directed phys G (endpoint g k).1 (endpoint g k).2 L (R k) (T k)) :
    let r := scale xs G D c R T
    let Q := decoded g R T
    Data g phys xs D G L c (2*r.den) (units Q r.num) (backflow g phys L Q r.num) ∧
    mass xs (units Q r.num) = r.num*paired xs R := by
  obtain ⟨leg,eq,hm⟩ := counters nd flows
  let r := scale xs G D c R T
  have opt : Opt (cap D c) (meter xs R T) (arcs xs G) r := maxRate _ _ _
  have fit : Feasible xs G D c (decoded g R T) r := by
    refine ⟨opt.den,?_⟩
    intro u hu
    rw [fits,hm _ hu]
    exact opt.feasible u hu
  exact ⟨convert leg fit nd active,by rw [total,eq]⟩

end Twin
