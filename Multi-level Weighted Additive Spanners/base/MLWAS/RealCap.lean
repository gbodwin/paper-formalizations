import MLWAS.Separation
namespace MLWAS.Continuous
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}
open Repair (hits bits imageOf avoids smallSets small_count small_mem pow_bits avoid_card
  hits_le in_avoid repeat_bound union_bound hubBits sample_size sample_sub Weights)


def Descend (G : Graph V) (x y z : V) :=
  s(y,z) ∈ G.E ∧ G.w s(y,z) + dist0 G x z = dist0 G x y ∧
  Walk G G.E x z (dist0 G x z)

theorem descent (p : Walk G G.E x y d) (ne : y ≠ x) :
    ∃ z, Descend G x y z := by
  obtain ⟨q,_⟩ := dist0_spec (G := G) (x := x) (y := y) (i := d) ⟨_,le_rfl,p⟩
  generalize h : dist0 G x y = l at q
  cases q.rev with
  | nil => contradiction
  | @cons y z x k e r =>
    obtain ⟨u,a⟩ := dist0_spec (G := G) (x := x) (y := z) (i := k) ⟨_,le_rfl,r.rev⟩
    have s := (Walk.cons e u.rev).rev
    have b := (dist0_spec (G := G) (x := x) (y := y) ⟨_,le_rfl,s⟩).2
    exact ⟨_,e,le_antisymm ((add_le_add le_rfl a).trans h.ge) b,u⟩

def parentEdge (G : Graph V) (x y : V) : Edges V :=
  if h : ∃ z, Descend G x y z then {s(y,h.choose)} else ∅

variable [Fintype V]

def tree (G : Graph V) (x : V) := univ.biUnion (parentEdge G x)

theorem tree_sub (G : Graph V) (x : V) : tree G x ⊆ G.E := by
  intro e he
  obtain ⟨y,_,m⟩ := mem_biUnion.mp he
  unfold parentEdge at m
  split at m
  next h =>
    rw [mem_singleton.mp m]
    exact h.choose_spec.1
  simp at m

theorem tree_size (G : Graph V) (x : V) : (tree G x).card ≤ Fintype.card V := by
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul (univ : Finset V) (fun y => (parentEdge G x y).card) 1
    (fun y _ => by unfold parentEdge; split <;> simp)

theorem tree_path (p : Walk G G.E x y d) :
    ∃ j ≤ d, Walk G (tree G x) y x j := by
  let lower := fun y => univ.filter fun z => dist0 G x z < dist0 G x y
  suffices aux : ∀ n y, (lower y).card = n → ∀ d, Walk G G.E x y d →
      ∃ j ≤ d, Walk G (tree G x) y x j from aux _ _ rfl _ p
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y e d r
    by_cases eq : y = x
    · subst y; exact ⟨_,nonneg Subset.rfl r,.nil _⟩
    have h := descent r eq
    let z := h.choose
    obtain ⟨edge,a,reach⟩ := h.choose_spec
    have small : dist0 G x z < dist0 G x y := by
      rw [← a]
      exact lt_add_of_pos_left _ (G.bounds _ edge).1
    have sub : lower z ⊂ lower y := by
      refine ⟨fun u hu => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.trans small⟩,?_⟩
      intro b
      have t := b (show z ∈ lower y from mem_filter.mpr ⟨mem_univ _,small⟩)
      exact (lt_irrefl _) (mem_filter.mp t).2
    obtain ⟨j,l,u⟩ := ih _ (lt_of_lt_of_eq (card_lt_card sub) e) z rfl _ reach
    have m : s(y,z) ∈ tree G x := mem_biUnion.mpr ⟨y,mem_univ _,
      by rw [parentEdge,dite_eq_left h]; exact mem_singleton_self _⟩
    have hi := (dist0_spec (G := G) (x := x) (y := y) (i := d) ⟨_,le_rfl,r⟩).2
    exact ⟨_,(add_le_add le_rfl l).trans (a.le.trans hi),.cons m u⟩

def forest (G : Graph V) (S : Finset V) := (active G S).biUnion (tree G)

theorem forest_spec (G : Graph V) (S : Finset V) :
    Spans G (forest G S) (2*G.W) S ∧ ∀ K, Spans G K (2*G.W) S →
      (forest G S).card ≤ 2*Fintype.card V*K.card := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨x,_,m⟩ := mem_biUnion.mp he
    exact tree_sub G x m
  · intro x hx y hy d p
    have l : d ≤ d+2*G.W := le_add_of_nonneg_right (by have := G.pos; positivity)
    by_cases eq : y = x
    · subst y; exact ⟨_,.nil _,(nonneg Subset.rfl p).trans l⟩
    have h : x ∈ active G S := mem_filter.mpr ⟨hx,y,hy,eq,_,p⟩
    obtain ⟨_,t,r⟩ := tree_path p
    exact ⟨_,r.rev.mono (fun _ he => mem_biUnion.mpr ⟨x,h,he⟩),t.trans l⟩
  · intro K ok
    apply card_biUnion_le.trans
    apply le_trans (sum_le_card_nsmul _ _ _ (fun x _ => tree_size G x))
    rw [smul_eq_mul]
    convert Nat.mul_le_mul_right (Fintype.card V) (active_lower ok) using 1
    ring

def estimate (G : Graph V) := overhead G * (tune G).U

def Output (G : Graph V) (S : Finset V) (H : Edges V) :=
  if 2*Fintype.card V ≤ estimate G then H = forest G S
  else Result G (tune G) S H

theorem cutoff (G : Graph V) (h : Fintype.card V ≤ width G) :
    2*Fintype.card V ≤ estimate G := by
  have a : 2 ≤ overhead G := by
    have b : 1 ≤ levels G := Nat.succ_pos _
    have c : 1 ≤ codeBits G := Nat.succ_pos _
    unfold overhead
    exact le_trans (by omega : 2 ≤ 8*codeBits G+8*hubBits V)
      (Nat.le_mul_of_pos_left _ b)
  exact Nat.mul_le_mul a (h.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

theorem output_exists (G : Graph V) (S : Finset V) : ∃ H, Output G S H := by
  unfold Output
  by_cases h : 2*Fintype.card V ≤ estimate G
  · exact ⟨_,by rw [ite_eq_left h]⟩
  simpa only [ite_eq_right h] using result_exists G (tune G) S

theorem output_spec (o : Output G S H) :
    Spans G H (2*G.W) S ∧ ∀ K, Spans G K (2*G.W) S →
      H.card ≤ min (2*Fintype.card V) (estimate G) * K.card := by
  unfold Output at o
  split at o
  next h => rw [min_eq_left h,o]; exact forest_spec G S
  next h => rw [min_eq_right (le_of_not_ge h)]; exact result_spec rfl o

variable {T : ℕ → Finset V} {L : ℕ} {R f : ℕ → Edges V}

theorem capped_bound (nested : Antitone T)
    (out : ∀ i < L, Output G (T i) (f i))
    (ok : Feasible (network G T nested) L R) :
    Feasible (network G T nested) L (rounding L f) ∧
    cost L (rounding L f) ≤ 4 * min (2*Fintype.card V) (estimate G) * cost L R := by
  obtain ⟨a,b⟩ := approx_round (P := network G T nested) (L := L)
    (q := ((min (2*Fintype.card V) (estimate G) : ℕ) : ℝ)) (by positivity)
    (f := f) (fun i hi => (output_spec (out i hi)).1)
    (fun i hi H h => by exact_mod_cast (output_spec (out i hi)).2 H h) ok
  exact ⟨a,by exact_mod_cast b⟩

theorem capped_five (G : Graph V) (nested : Antitone T) (L : ℕ) :
    ∃ f, (∀ i < L, Output G (T i) (f i)) ∧
      Feasible (network G T nested) L (rounding L f) ∧
      ∀ R, Feasible (network G T nested) L R →
        cost L (rounding L f) ≤ 4*min (2*Fintype.card V) (estimate G)*cost L R := by
  let f := fun i => (output_exists G (T i)).choose
  have out : ∀ i < L, Output G (T i) (f i) :=
    fun i _ => (output_exists G (T i)).choose_spec
  exact ⟨f,out,round_valid (fun i hi => (output_spec (out i hi)).1),
    fun _ ok => (capped_bound nested out ok).2⟩

end
end MLWAS.Continuous

