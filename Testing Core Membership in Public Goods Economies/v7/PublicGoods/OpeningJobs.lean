import PublicGoods.PackWidth
set_option autoImplicit false
namespace PublicGoods.Exact.Bits
open Economy
variable {n k b : ℕ}

def floorRows (D : Data n k) (a : QV n) : List (Row n) :=
  (List.finRange n).map fun i => ⟨payQ D a i - payQ D 0 i,0⟩
def floorJob (D : Data n k) (a : QV n) := unitJob (floorRows D a)
def floorWidth (n b : ℕ) := evalWidth n b b + evalWidth n b b + 1

theorem floor_width {D : Data n k} {a : QV n} (h : Input b D a) :
    light (floorJob D a) (floorWidth n b) ∧ (floorJob D a).length = n := by
  constructor
  · simp only [light,floorJob,unitJob,floorRows,List.forall_mem_map]
    exact fun i _ => ⟨Small.one _,(pay_width h.1 h.2 i).sub
      (pay_width h.1 (x := 0) (fun _ => Small.zero _) i),fun _ => Small.zero _⟩
  simp [floorJob,unitJob,floorRows]

theorem floor_eq (D : Data n k) (a : QV n) (x : RV n) (z : ℝ) :
    Primal (floorJob D a) x z ↔ x ∈ Box ∧ z ∈ FloorLP (pay D (liftQ a) - pay D 0) := by
  have hh : liftQ (0 : QV n) = 0 := by ext; simp [liftQ]
  rw [floorJob,unit_iff]
  simp [Holds,floorRows,Row.eval,FloorLP,cast_pay,hh]

theorem floor_reply (D : Data n k) (a : QV n) (t : Ticket (floorJob D a)) (h : Verify _ t) :
    let T := pay D (liftQ a) - pay D 0
    (t.z:ℝ) ∈ FloorLP T ∧ IsMaxOn id (FloorLP T) (t.z:ℝ) :=
  ⟨((floor_eq _ _ _ _).mp (verified_primal h)).2,fun _ hy =>
    optimal h ((floor_eq _ _ _ _).mpr ⟨zero_box,hy⟩)⟩

theorem floor_legal [NeZero n] (D : Data n k) (a : QV n) : Legal (floorJob D a) := by
  apply unit_legal
  intro h
  have he := congrArg List.length h
  simp [floorRows,NeZero.ne n] at he

theorem ones (n : ℕ) : feasibleQ (1 : QV n) := fun _ => ⟨zero_le_one,le_rfl⟩

theorem grand_reply [NeZero n] (D : Data n k) (hd : Valid D) (a : QV n)
    (t : Ticket (gainJob D a 1 (List.finRange n))) (h : Verify _ t) :
    let E := economy D hd
    E.Opt 1 (E.u (liftQ a)) (liftQ t.x) ∧ E.gain (E.u (liftQ a)) (liftQ t.x) = t.z := by
  let E := economy D hd
  obtain ⟨_,_,hr⟩ := (gain_eq _ _ _ _ (ones n) _ _).mp (verified_primal h)
  have hx : liftQ t.x ∈ Box := (verified_primal h).1
  have hlo : (t.z : ℝ) ≤ E.gain (E.u (liftQ a)) (liftQ t.x) :=
    (Finset.le_inf'_iff _ _).mpr fun i _ => le_sub_iff_add_le.mpr (hr i (List.mem_finRange i))
  have hhi (y : RV n) (hy : y ∈ Box) : E.gain (E.u (liftQ a)) y ≤ t.z := by
    have he : liftQ (1 : QV n) = 1 := by ext; simp [liftQ]
    exact optimal h ((gain_eq _ _ _ _ (ones n) _ _).mpr ⟨by rw [he]; exact hy,
      fun i hi => False.elim (hi (List.mem_finRange i)),fun i _ =>
        le_sub_iff_add_le.mp (E.gain_le _ _ i)⟩)
  exact ⟨⟨hx,fun y hy => (hhi y hy).trans hlo⟩,le_antisymm (hhi _ hx) hlo⟩

end PublicGoods.Exact.Bits
