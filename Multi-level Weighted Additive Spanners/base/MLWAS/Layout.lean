import MLWAS.CutFive
namespace MLWAS.Continuous.Cut
open Finset
noncomputable section
open scoped Classical
open Pack
open Repair (hubBits)
variable {V : Type} [Fintype V] {G : Continuous.Graph V} {K H : Edges V}
  {x y z : V} {e : Sym2 V} {d i : ℝ} {S Z : Finset V} {D : Trip G} {T : Finset (Trip G)}

def incidentK (K : Edges V) (x : V) := ∃ y, s(x,y) ∈ K

def boundary (K : Edges V) (f : V → ℕ) (j : ℕ) :=
  univ.filter fun x => f x < j ∧ ∃ y, s(x,y) ∈ K ∧ j ≤ f y

structure Layout (K : Edges V) (w : ℕ) where
  f : V → ℕ
  interval : ∀ x, incidentK K x → f x < 2*K.card
  inj : ∀ x y, incidentK K x → incidentK K y → f x = f y → x = y
  width : ∀ j, (boundary K f j).card ≤ w

variable {w q : ℕ} (a : Layout K w)

def marks (a : Layout K w) (q : ℕ) :=
  (range (2*K.card/q)).biUnion fun i => boundary K a.f ((i+1)*q)

theorem few_marks (q : ℕ) :
    (marks a q).card ≤ 2*K.card/q * w := by
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul (range (2*K.card/q))
    (fun i => (boundary K a.f ((i+1)*q)).card) w (fun i _ => a.width _)

theorem adjacent_le (pos : 0 < q) (e : s(x,y) ∈ keep K (marks a q)) :
    a.f y / q ≤ a.f x / q := by
  by_contra! lt
  have v : a.f x/q < 2*K.card/q :=
    lt.trans_le (Nat.div_le_div_right (a.interval y ⟨x,by rw [Sym2.eq_swap]; exact (mem_filter.mp e).1⟩).le)
  have h : x ∈ marks a q := by
    refine mem_biUnion.mpr ⟨_,mem_range.mpr v,mem_filter.mpr ⟨mem_univ _,?_,y,(mem_filter.mp e).1,?_⟩⟩
    · exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
    · exact (Nat.le_div_iff_mul_le pos).mp lt
  exact (mem_filter.mp e).2 x h (Sym2.mem_mk_left ..)

theorem adjacent (pos : 0 < q) (e : s(x,y) ∈ keep K (marks a q)) :
    a.f x/q = a.f y/q := by
  exact le_antisymm (adjacent_le a pos (by rw [Sym2.eq_swap]; exact e)) (adjacent_le a pos e)

theorem on_walk (pos : 0 < q) (p : Walk G (keep K (marks a q)) x y d) :
    a.f x/q = a.f y/q ∧ (incidentK K y → incidentK K x) := by
  induction p with
  | nil => exact ⟨rfl,id⟩
  | cons e _ ih => exact ⟨(adjacent a pos e).trans ih.1,fun _ => ⟨_,(mem_filter.mp e).1⟩⟩

theorem block_card (j : ℕ) (pos : 0 < q) :
    (univ.filter (fun x => incidentK K x ∧ a.f x/q = j)).card ≤ q := by
  apply le_trans _ (card_range q).le
  apply card_le_card_of_injOn (fun x => a.f x%q)
  · intro x _
    exact mem_range.mpr (Nat.mod_lt _ pos)
  intro x hx y hy eq
  obtain ⟨u,v⟩ := (mem_filter.mp hx).2
  obtain ⟨r,s⟩ := (mem_filter.mp hy).2
  apply a.inj x y u r
  calc
    _ = a.f x%q + q*(a.f x/q) := (Nat.mod_add_div _ _).symm
    _ = a.f y%q + q*(a.f y/q) := by rw [show a.f x%q = a.f y%q from eq,v,s]
    _ = _ := Nat.mod_add_div _ _

theorem local_bound (G : Graph V) (S : Finset V) (pos : 0 < q)
    (e : Sym2 V) (he : e ∈ keep K (marks a q)) :
    (localSet G S (keep K (marks a q)) e).card ≤ q := by
  induction e using Sym2.ind with
  | _ x y =>
    apply le_trans _ (block_card a (a.f x/q) pos)
    apply card_le_card
    intro z m
    obtain ⟨_,u,b,d,p⟩ := mem_filter.mp m
    obtain ⟨eq,inc⟩ := on_walk a pos p
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [Sym2.mem_iff] at b
    rcases b with rfl|rfl
    · exact ⟨inc ⟨_,(mem_filter.mp he).1⟩,eq⟩
    exact ⟨inc ⟨_,by rw [Sym2.eq_swap]; exact (mem_filter.mp he).1⟩,
      eq.trans (adjacent a pos he).symm⟩

theorem component_price (G : Graph V) (S : Finset V)
    (q : ℕ) (Z : Finset V) (small : ∀ e ∈ keep K Z, (localSet G S (keep K Z) e).card ≤ q) :
    price G S K ≤ Fintype.card V * Z.card + 4*levels G*(K.card*q) := by
  apply ((least G S K).choose_spec Z).trans
  rw [charge_eq]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  have h : participation G S K Z ≤ (keep K Z).card*q :=
    sum_le_card_nsmul _ _ _ small
  exact h.trans (Nat.mul_le_mul_right _ (card_filter_le ..))

theorem ordered_price (G : Graph V) (S : Finset V) (pos : 0 < q)
    (sq : Fintype.card V ≤ q*q) (l : Nonempty (Layout K w)) :
    price G S K ≤ (2*w+4*levels G)*q*K.card := by
  obtain ⟨u⟩ := l
  apply (component_price G S q _ (local_bound u G S pos)).trans
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul sq (few_marks u q)) (le_refl _))
  have t := Nat.mul_le_mul_left (q*w) (Nat.div_mul_le_self (2*K.card) q)
  convert Nat.add_le_add t (le_refl (4*levels G*(K.card*q))) using 1 <;> ring

end
end MLWAS.Continuous.Cut

