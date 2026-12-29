import LocalError.Mass

noncomputable section
namespace LocalError.Network
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {N : Network V} {s t : V}
    {T H : Finset (Sym2 V)} {g r : ℝ}

def touch (T : Finset (Sym2 V)) (S : Finset V) :=
  T.filter (fun e => ∃ x ∈ S, x ∈ e)

theorem touch_weight (N : Network V) (T : Finset (Sym2 V)) (S : Finset V) (hg : 0 ≤ g) :
    N.weight (touch T S) ≤ ∑ x ∈ S, N.mass T g x := by
  unfold mass
  rw [sum_add_distrib,sum_comm]
  apply le_add_of_nonneg_of_le (sum_nonneg (fun _ _ => hg))
  unfold weight touch
  calc
    _ ≤ ∑ e ∈ T.filter (fun e => ∃ x ∈ S, x ∈ e), ∑ x ∈ S,
        if x ∈ e then N.w e else 0 := by
      apply sum_le_sum
      intro e he
      obtain ⟨x,hx,hxe⟩ := (mem_filter.mp he).2
      have h := single_le_sum (f := fun x => if x ∈ e then N.w e else 0)
        (fun _ _ => by split; exacts [(N.pos _).le,le_rfl]) hx
      simpa [hxe] using h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ =>
      sum_nonneg (fun _ _ => by split; exacts [(N.pos _).le,le_rfl])

theorem touch_walk (p : N.G.Walk s t) (hp : Uses T p) (S : Finset V)
    (close : ∀ y, N.Route (touch T S) s y (N.weight (touch T S)) → y ∈ S) :
    t ∈ S := by
  have h : ∀ y, ∀ q : N.G.Walk s y, Uses T q → Uses (touch T S) q := by
    intro y q
    induction q using Walk.concatRec with
    | Hnil => simp [Uses]
    | @Hconcat _ u v q a ih =>
      intro hu
      rw [Walk.concat_eq_append,uses_append] at hu ⊢
      have hq := ih p hp close hu.1
      have hx := close u (bypass_route q hq)
      refine ⟨hq,?_⟩
      intro e he
      have he' : e = s(u,v) := by simpa using he
      exact mem_filter.mpr ⟨hu.2 e he,u,hx,he'.symm ▸ Sym2.mem_mk_left u v⟩
  exact close t (bypass_route p (h t p hp))

variable [Fintype V]

def ball (N : Network V) (T : Finset (Sym2 V)) (s : V) (r : ℝ) : Finset V :=
  univ.filter (fun y => N.Route T s y r)

omit [DecidableEq V] in
theorem mem_ball : t ∈ N.ball T s r ↔ N.Route T s t r := by simp [ball]

/-- Continuous replacement for MST subdivision. Every boundary edge
contributes its entire weight to the mass of its inner endpoint. -/
theorem ball_mass (ht : N.Connected T) (hg : 0 ≤ g)
    (hr : r ≤ N.weight T) (s : V) :
    r ≤ ∑ x ∈ N.ball T s r, N.mass T g x := by
  let S := N.ball T s r
  apply le_trans _ (N.touch_weight T S hg)
  by_contra! h
  have all (y : V) : y ∈ S := by
    obtain ⟨p,hp⟩ := ht s y
    apply touch_walk p hp
    exact fun _ q => mem_ball.mpr ((q.mono (filter_subset _ _)).weaken h.le)
  have sub : T ⊆ touch T S := by
    intro e he
    refine mem_filter.mpr ⟨he,?_⟩
    clear he
    induction e using Sym2.inductionOn with
    | _ a b => exact ⟨a,all a,Sym2.mem_mk_left _ _⟩
  exact (not_lt.mpr (hr.trans (N.weight_mono sub))) h

end LocalError.Network
