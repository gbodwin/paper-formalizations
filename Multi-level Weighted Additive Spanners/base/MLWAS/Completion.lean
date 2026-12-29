import MLWAS.FreeRun
namespace MLWAS.Continuous.Probe
open Finset
noncomputable section
open scoped Classical
open Pack
open Repair (hubBits)
variable {V : Type} [Fintype V] {G : Continuous.Graph V} {K H F : Edges V}
  {x y z : V} {e : Sym2 V} {d i : ℝ} {S : Finset V} {D : Trip G} {T : Finset (Trip G)}
  {q : ℕ}
variable {p : Move V} {J : Groups V}

def overhead (G : Graph V) := 4*levels G*(hubBits V+1)

def complete (G : Graph V) (S : Finset V) (H : Edges V) :=
  if sub : H ⊆ G.E then H ∪ (exists_run sub (Subset.rfl (s:=owed G S H))).choose else ∅

theorem completion (S : Finset V) (sub : H ⊆ G.E) :
    Spans G (complete G S H) (2*G.W) S ∧
    ∀ K ⊆ G.E, ∀ J, Routes G S K H J →
      (complete G S H).card ≤ H.card + overhead G*load K H J := by
  rw [complete,dite_eq_left sub]
  let b := exists_run sub (Subset.rfl (s:=owed G S H))
  obtain ⟨s,c⟩ := achieved b.choose_spec
  refine ⟨⟨union_subset sub s,?_⟩,?_⟩
  · intro x hx y hy t p
    by_cases eq : x = y
    · subst y; exact ⟨_,.nil _,by linarith [nonneg Subset.rfl p,G.pos]⟩
    obtain ⟨d,r,l⟩ := shortest Subset.rfl (show ∃ t, Walk G G.E x y t from ⟨_,p⟩)
    let D : Trip G := ⟨x,y,d,r,l⟩
    have a : Within G (H ∪ b.choose) x y (limit D) := by
      by_cases h : Within G H x y (limit D)
      · obtain ⟨_,lt,w⟩ := h
        exact ⟨_,lt,w.mono subset_union_left⟩
      exact c D (mem_filter.mpr ⟨mem_filter.mpr ⟨Cube.trip_mem _,hx,hy,eq⟩,h⟩)
    obtain ⟨_,m,w⟩ := a
    exact ⟨_,w,m.trans (add_le_add (l _ p) le_rfl)⟩
  intro K ok J routes
  have sz : (owed G S H).card ≤ 2^hubBits V :=
    (card_filter_le ..).trans ((card_filter_le ..).trans ((Cube.trip_count G).trans (Repair.pow_bits _).le))
  have u := (paid sub ok routes Subset.rfl b.choose_spec).trans
    (mul_le_mul_of_nonneg_left ((harm_mono sz).trans (harm_pow _)) (by positivity))
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  rw [show overhead G*load K H J = 4*(levels G * load K H J)*(hubBits V+1) by unfold overhead; ring]
  exact_mod_cast u

def solveAt (G : Graph V) (S : Finset V) (q : ℕ) :=
  if Spans G (forced G S) (2*G.W) S then forced G S
  else cheaper (Pack.solve G S) (complete G S (start G S q))

theorem solve_spec (G : Graph V) (S : Finset V) (pos : 0 < q) :
    Spans G (solveAt G S q) (2*G.W) S ∧
      (↑(solveAt G S q).card:ℝ) ≤ 2*Pack.factor G*Fintype.card V*Real.sqrt (active G S).card ∧
      ∀ K ⊆ G.E, ∀ J, Routes G S K (start G S q) J →
        (solveAt G S q).card ≤ (start G S q).card + overhead G*load K (start G S q) J := by
  obtain ⟨u,v,_⟩ := start_ok (input_ok G S) pos
  obtain ⟨s,d⟩ := Pack.solver G S
  obtain ⟨a,b⟩ := completion S v
  unfold solveAt
  split
  next h =>
    exact ⟨h,(Nat.cast_le.mpr (card_le_card (required s))).trans d,
      fun K _ J _ => (card_le_card u).trans (Nat.le_add_right ..)⟩
  obtain ⟨f,e⟩ := picked s a
  rw [e]
  exact ⟨f,(Nat.cast_le.mpr (min_le_left ..)).trans d,
    fun K k J r => (min_le_right ..).trans (b K k J r)⟩

theorem forced_exact (h : Spans G (forced G S) (2*G.W) S) (q : ℕ) :
    solveAt G S q = forced G S ∧ ∀ K, Spans G K (2*G.W) S → forced G S ⊆ K :=
  ⟨by rw [solveAt,ite_eq_left h],fun _ k => required k⟩

theorem residual_size (ok : Spans G K (2*G.W) S) (pos : 0 < q) :
    (solveAt G S q).card ≤ q*K.card +
      overhead G * ((K.card - (forced G S).card)*S.card) := by
  have h := (solve_spec G S pos).2.2 K ok.1 _ (all_routes ok _)
  obtain ⟨u,_,t⟩ := start_ok ok pos
  apply h.trans
  refine Nat.add_le_add ((Nat.le_add_right ..).trans t) (Nat.mul_le_mul_left _ ?_)
  unfold load
  rw [sum_const,smul_eq_mul,← card_sdiff_of_subset (required ok)]
  exact Nat.mul_le_mul_right _ (card_le_card (sdiff_subset_sdiff Subset.rfl u))

end
end MLWAS.Continuous.Probe

