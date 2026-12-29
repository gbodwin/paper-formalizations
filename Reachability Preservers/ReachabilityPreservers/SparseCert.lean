import ReachabilityPreservers.SparseSize

namespace ReachabilityPreservers.MDGC.Sparse
variable {V : Type*} [LinearOrder V] [Fintype V]

def objective (t : Tree V) (x : Assignment V) := bill (fill x.gate [] t)

def verify (t : Tree V) (Q : Graph V) (x : Assignment V) (z : Prices V) : Bool :=
  check x (rows t Q) && decide (0 ≤ z.reward ∧ objective t x = z.amount Q t)

theorem verified_iff (t : Tree V) (Q : Graph V) (x : Assignment V) (z : Prices V)
    (fixed : shape t = t) :
    verify t Q x z = true ↔ check x (rows t Q) = true ∧
      treeCheck t (fill x.gate [] t) Q z = true := by
  simp only [verify,treeCheck,Bool.and_eq_true,treePrimal_iff,objective]
  exact ⟨fun ⟨m,e⟩ => ⟨m,⟨(fill_shape t x.gate []).trans fixed,project m⟩,e⟩,
    fun ⟨m,_,e⟩ => ⟨m,e⟩⟩

theorem optimal_iff (t : Tree V) (Q : Graph V) (x : Assignment V) (fixed : shape t = t) :
    (∃ z, verify t Q x z = true) ↔
      check x (rows t Q) = true ∧
      ∀ y, check y (rows t Q) = true → objective t x ≤ objective t y := by
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨m,w⟩ := (verified_iff _ _ _ _ fixed).mp e
    exact ⟨m,fun y n => (tree_optimal w).2 _ ⟨(fill_shape t y.gate []).trans fixed,project n⟩⟩
  rintro ⟨m,u⟩
  have opt : Optimal t (fill x.gate [] t) Q := by
    refine ⟨⟨(fill_shape t x.gate []).trans fixed,project m⟩,?_⟩
    rintro v ⟨e,n,h⟩
    obtain ⟨y,a⟩ := realized e
    have c := u (actual t y) ((lift_iff _ _ _).mpr (by rw [a];exact ⟨n,h⟩))
    change objective t x ≤ bill (fill y [] t) at c
    rw [a] at c
    exact c
  obtain ⟨z,e⟩ := (Cert.tree_iff t _ Q).mpr opt
  exact ⟨z,(verified_iff _ _ _ _ fixed).mpr ⟨m,e⟩⟩

def issue (t : Tree V) (Q : Graph V) : Assignment V × Prices V :=
  let a := (Sep.run t Q).solution
  (actual t a.x,combinePrices t a.z)

theorem issued (t : Tree V) (Q : Graph V) (fixed : shape t = t) (ok : 1 ≤ funds t Q) :
    verify t Q (issue t Q).1 (issue t Q).2 = true := by
  have h := (Sep.run_ok t Q fixed ok).1
  have m := (tree_optimal h).1
  exact (verified_iff _ _ _ _ fixed).mpr ⟨(lift_iff _ _ _).mpr m.2,h⟩

end ReachabilityPreservers.MDGC.Sparse
