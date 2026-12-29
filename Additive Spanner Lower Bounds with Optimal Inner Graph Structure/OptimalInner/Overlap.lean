import OptimalInner.Outer

/-! Uniqueness of the start from a shared vertex and directions, and
Claim 4.5 for the actual alternating trajectories in either parity. -/
namespace OptimalInner.Outer

variable {r x y u v : ℤ} {p q : Vertex} {i j k l : ℕ}

def Slab (r : ℤ) (p : Vertex) : Prop := p.side = false ∧ 0 < p.z ∧ 8*p.z ≤ r^2

theorem track_add (x y : ℤ) (p : Vertex) (i j : ℕ) :
    track x y p (i+j) = track x y (track x y p i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc, track, ih]; rfl

theorem two (x y : ℤ) (p : Vertex) :
    track x y p 2 = ⟨p.side,p.x+x,p.y+y,p.z+x^2+y^2⟩ := by
  rcases p with ⟨b,a,c,d⟩
  cases b <;> simp [track,follow,advance,coord]
  ring

theorem track_injective (x y : ℤ) (n : ℕ) :
    Function.Injective (fun p => track x y p n) := by
  have h : Function.Injective (follow x y) := by
    intro a b he
    have he' : track x y a 2 = track x y b 2 := congrArg (follow x y) he
    rw [two,two] at he'
    rcases a with ⟨aa,ax,ay,az⟩
    rcases b with ⟨bb,bx,byy,bz⟩
    simpa using he'
  induction n with
  | zero => exact Function.injective_id
  | succ n ih => exact h.comp ih

theorem z_step (hr : 0 < r) (hx : allowed r x) (hy : allowed r y) (p : Vertex) (n : ℕ) :
    4 * (track x y p n).z + r^2 ≤ 4 * (track x y p (n+1)).z := by
  let a := track x y p n
  let w := coord x y a.side
  have hw : r ≤ 2*w := (coord_ok hx hy a.side).1
  have ez : (advance a w).z = a.z + w^2 := by unfold advance; split <;> rfl
  change 4*a.z + r^2 ≤ 4*(advance a w).z
  rw [ez]
  linarith [pow_le_pow_left₀ hr.le hw 2]

theorem z_mono (hr : 0 < r) (hx : allowed r x) (hy : allowed r y) (p : Vertex) :
    StrictMono (fun i => (track x y p i).z) := by
  apply strictMono_nat_of_lt_succ
  intro n
  linarith [z_step hr hx hy p n, sq_pos_of_pos hr]

theorem index_le (hr : 0 < r) (hx : allowed r x) (hy : allowed r y)
    (hp : Slab r p) (hq : Slab r q) (meet : track x y p i = track x y q j) : j ≤ i := by
  by_contra! lt
  have e : p = track x y q (j-i) := by
    apply track_injective x y i
    change track x y p i = track x y (track x y q (j-i)) i
    rw [← track_add, Nat.sub_add_cancel lt.le, meet]
  have hs := z_step hr hx hy q 0
  have hn : (track x y q 1).z ≤ (track x y q (j-i)).z :=
    (z_mono hr hx hy q).monotone (by omega)
  rw [← e] at hn
  change 4*q.z + r^2 ≤ 4*(track x y q 1).z at hs
  linarith [hp.2.2, hq.2.1, sq_nonneg r]

theorem recover (hr : 0 < r) (hx : allowed r x) (hy : allowed r y)
    (hp : Slab r p) (hq : Slab r q) (meet : track x y p i = track x y q j) :
    p = q ∧ i = j := by
  have eq := (index_le hr hx hy hq hp meet.symm).antisymm (index_le hr hx hy hp hq meet)
  subst j
  exact ⟨track_injective x y i meet,rfl⟩

theorem endpoints (hr : 0 < r) (hx : allowed r x) (hy : allowed r y)
    (hu : allowed r u) (hv : allowed r v)
    (finish : track x y p i = track u v p j) :
    i = j ∧ ∀ n ≤ i, track x y p n = track u v p n := by
  rcases le_total i j with h | h
  · exact unique_shortest hr hu hv (walk_track hx hy p i) rfl finish h |>.imp_right
      (fun f n hn => f n (hn.trans h))
  · obtain ⟨e,eq⟩ := unique_shortest hr hx hy (walk_track hu hv p j) rfl finish.symm h
    exact ⟨e.symm,fun n hn => (eq n hn).symm⟩

/-- If two common vertices are separated by at least two steps, the
starting point and both directions must agree. Hence distinct critical
paths can share at most one edge and no more than two vertices. -/
theorem claim_4_5 (hr : 0 < r) (hx : allowed r x) (hy : allowed r y)
    (hu : allowed r u) (hv : allowed r v)
    (hp : Slab r p) (hq : Slab r q)
    (first : track x y p i = track u v q k)
    (last : track x y p j = track u v q l) (sep : i+2 ≤ j) :
    p = q ∧ x = u ∧ y = v := by
  have h : (track x y p i).z < (track x y p j).z := z_mono hr hx hy p (by omega)
  rw [first,last] at h
  have kl : k < l := (z_mono hr hu hv q).lt_iff_lt.mp h
  have eq : track x y (track x y p i) (j-i) = track u v (track x y p i) (l-k) := by
    rw [← track_add, Nat.add_sub_of_le (by omega : i ≤ j), last, first,
      ← track_add, Nat.add_sub_of_le kl.le]
  have e := (endpoints hr hx hy hu hv eq).2 2 (by omega)
  rw [two,two] at e
  have ex : x = u := add_left_cancel (congrArg Vertex.x e)
  have ey : y = v := add_left_cancel (congrArg Vertex.y e)
  subst u
  subst v
  exact ⟨(recover hr hx hy hp hq first).1,rfl,rfl⟩

end OptimalInner.Outer
