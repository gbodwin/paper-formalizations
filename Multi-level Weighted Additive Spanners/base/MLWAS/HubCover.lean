import MLWAS.Density
namespace MLWAS.Continuous.Pack
open Finset
noncomputable section
open scoped Classical
open Repair (bits hubBits)
variable {V : Type} {G : Continuous.Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}

variable [Fintype V] {T : Finset (Trip G)} {p : OptionId V}

def rest (S : Finset V) (T : Finset (Trip G)) (p : OptionId V) :=
  T.filter fun d => ¬serves S p d
theorem rest_count (S : Finset V) (T : Finset (Trip G)) (p : OptionId V) :
    (rest S T p).card + (reachedBy S T p).card = T.card := by
  rw [add_comm]; exact card_filter_add_card_filter_not ..

theorem select (m : T ⊆ demand G S) (ne : T.Nonempty) :
    ∃ p, BestHub S T p ∧ (rest S T p).card < T.card := by
  obtain ⟨D,h⟩ := ne
  obtain ⟨W,u,j,l,r,_⟩ := options_for (input_ok G S) (m h)
  obtain ⟨e,he⟩ := card_pos.mp ((show 0 < scale j by unfold scale; positivity).trans_le r)
  obtain ⟨p,a,b⟩ := exists_max_image (options G.E G) (score S T)
    ⟨(e,j),mem_product.mpr ⟨u he,mem_range.mpr l⟩⟩
  have best : BestHub S T p := ⟨a,b⟩
  refine ⟨_,best,?_⟩
  have d := density (input_ok G S) m best
  have v : 0 < (T.card:ℝ) * scale p.2 := by
    have := card_pos.mpr (show T.Nonempty from ⟨D,h⟩)
    unfold scale; positivity
  have n : (reachedBy S T p).card ≠ 0 := by
    intro e; rw [e,Nat.cast_zero,mul_zero] at d; exact v.not_ge d
  have := rest_count S T p
  omega

inductive Buys (G : Graph V) (S : Finset V) : Finset (Trip G) → Edges V → Prop
  | empty : Buys G S ∅ ∅
  | step {T : Finset (Trip G)} {p : OptionId V} {H : Edges V} :
    BestHub S T p → (rest S T p).card < T.card →
    Buys G S (rest S T p) H → Buys G S T (bundle G S p ∪ H)

theorem purchase (m : T ⊆ demand G S) : ∃ H, Buys G S T H := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with e|ne
    · subst T; exact ⟨_,.empty⟩
    obtain ⟨p,b,r⟩ := select m ne
    have s : rest S T p ⊆ T := filter_subset .. 
    obtain ⟨H,h⟩ := ih _ ⟨s,fun u => r.not_ge (card_le_card u)⟩ (s.trans m)
    exact ⟨_,.step b r h⟩

theorem purchased (h : Buys G S T H) :
    H ⊆ G.E ∧ ∀ D ∈ T, Within G H D.x D.y (limit D) := by
  induction h with
  | empty => simp
  | @step T p H b r _ ih =>
    refine ⟨union_subset attach_sub ih.1,?_⟩
    intro D h
    by_cases a : serves S p D
    · obtain ⟨_,l,w⟩ := a
      exact ⟨_,l,w.mono subset_union_left⟩
    obtain ⟨_,l,w⟩ := ih.2 D (mem_filter.mpr ⟨h,a⟩)
    exact ⟨_,l,w.mono subset_union_right⟩

theorem paid (ok : Spans G K (2*G.W) S) (m : T ⊆ demand G S) (h : Buys G S T H) :
    (H.card:ℝ) ≤ 4*(active G S).card*K.card*levels G*harm T.card := by
  induction h with
  | empty => simp [harm]
  | @step T p H b r _ ih =>
    have u := ih ((filter_subset ..).trans m)
    have q := density ok m b
    have a := harm_step (rest S T p).card (reachedBy S T p).card
    rw [rest_count] at a
    have eq : (scale p.2:ℝ) ≤ (K.card:ℝ)*levels G*(harm T.card-harm (rest S T p).card) := by
      apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.zero_lt_of_lt r) : (0:ℝ) < T.card)
      exact q.trans ((mul_le_mul_of_nonneg_left a (by positivity)).trans_eq (by ring))
    have t := mul_le_mul_of_nonneg_left eq (show (0:ℝ) ≤ 4*(active G S).card by positivity)
    apply (Nat.cast_le (α:=ℝ) |>.mpr (card_union_le ..)).trans
    rw [Nat.cast_add]
    have z : ((bundle G S p).card:ℝ) ≤ 4*(active G S).card*scale p.2 := by
      exact_mod_cast bundle_card G S p
    linarith only [u,t,z]

def few (G : Graph V) (S : Finset V) :=
  (purchase (Subset.rfl (s:=demand G S))).choose

theorem few_spec (G : Graph V) (S : Finset V) :
    Spans G (few G S) (2*G.W) S ∧ ∀ K, Spans G K (2*G.W) S →
      (↑(few G S).card:ℝ) ≤ 4*(active G S).card*K.card*levels G*(hubBits V+1:ℝ) := by
  have h : Buys G S (demand G S) (few G S) := (purchase (Subset.rfl (s:=demand G S))).choose_spec
  obtain ⟨sub,cover⟩ := purchased h
  refine ⟨⟨sub,?_⟩,?_⟩
  · intro x hx y hy t p
    by_cases eq : x = y
    · subst y; exact ⟨_,.nil _,by linarith [nonneg Subset.rfl p,G.pos]⟩
    obtain ⟨d,r,l⟩ := shortest Subset.rfl (show ∃ t, Walk G G.E x y t from ⟨_,p⟩)
    let D : Trip G := ⟨x,y,d,r,l⟩
    obtain ⟨_,a,w⟩ := cover D (mem_filter.mpr ⟨Cube.trip_mem _,hx,hy,eq⟩)
    exact ⟨_,w,a.trans (add_le_add (l _ p) le_rfl)⟩
  intro K ok
  have sz : (demand G S).card ≤ 2^hubBits V :=
    (card_filter_le ..).trans ((Cube.trip_count G).trans (Repair.pow_bits _).le)
  exact (paid ok Subset.rfl h).trans
    (mul_le_mul_of_nonneg_left ((harm_mono sz).trans (harm_pow _)) (by positivity))

end
end MLWAS.Continuous.Pack

