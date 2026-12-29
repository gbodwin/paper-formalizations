import Directed.Split

/-! A total, executable reference optimizer. Search success follows from
the *proved* strong duality theorem instantiated over the rational field. -/
namespace Directed.Rational
open Finset
variable {E : Type} [Fintype E] [DecidableEq E]

def grid (n : ℕ) : Finset ℚ :=
  (range (n+2)).biUnion fun a => (range (n+1)).image fun b => (a : ℚ)/(b+1 : ℕ)

def vectors (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) : Finset (I → ℚ) :=
  Fintype.piFinset (fun _ => grid n)

def height (x : E → ℚ) :=
  univ.sup fun i => max (x i).num.natAbs (x i).den

theorem mem_grid {q : ℚ} {n : ℕ} (h : 0 ≤ q) (hm : max q.num.natAbs q.den ≤ n) : q ∈ grid n := by
  have hd := q.den_pos
  refine mem_biUnion.mpr ⟨q.num.natAbs,mem_range.mpr (by omega),
    mem_image.mpr ⟨q.den-1,mem_range.mpr (by omega),?_⟩⟩
  rw [Nat.sub_add_cancel hd, ← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h)]
  exact Rat.num_div_den q

theorem mem_vectors {x : E → ℚ} {n : ℕ} (h : ∀ i, 0 ≤ x i) (hm : height x ≤ n) :
    x ∈ vectors E n :=
  Fintype.mem_piFinset.mpr fun i => mem_grid (h i) ((le_sup (mem_univ i)).trans hm)

variable (R : Finset (Finset E)) (c : E → ℚ)

def primals (n : ℕ) := (vectors ↥R n).filter (Packs c)
def duals (n : ℕ) := (vectors E n).filter (Covers R)

def best (n : ℕ) :=
  let costs := (duals R n).image (bill c)
  if h : costs.Nonempty then costs.min' h else 0

def answers (n : ℕ) :=
  let t := best R c n
  ((primals R c n).filter (fun f => ∑ S, f S = t)) ×ˢ
    ((duals R n).filter (fun w => (∀ i, 0 ≤ w i) ∧ bill c w = t))

theorem vectors_nonnegative {n : ℕ} {x : E → ℚ} (h : x ∈ vectors E n) (i : E) : 0 ≤ x i := by
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp (Fintype.mem_piFinset.mp h i)
  obtain ⟨b,_,hb⟩ := mem_image.mp ha
  rw [← hb]
  positivity

theorem answer_spec {n : ℕ} {p : (↥R → ℚ) × (E → ℚ)} (hp : p ∈ answers R c n) :
    Optimal c p.2 p.1 := by
  obtain ⟨hf,hw⟩ := mem_product.mp hp
  obtain ⟨hpf,he⟩ := mem_filter.mp hf
  obtain ⟨hpw,h0,he'⟩ := mem_filter.mp hw
  exact ⟨(mem_filter.mp hpf).2,h0,(mem_filter.mp hpw).2,he.trans he'.symm⟩

theorem termination (hc : ∀ i, 0 ≤ c i) (he : ∅ ∉ R) :
    ∃ n, (answers R c n).Nonempty := by
  obtain ⟨f,w,hf,hw,hcov,heq⟩ := strong hc he
  let n := max (height f) (height w)
  have hw' : w ∈ duals R n := mem_filter.mpr ⟨mem_vectors hw (le_max_right _ _),hcov⟩
  have hb : bill c w = best R c n := by
    let costs := (duals R n).image (bill c)
    have h : bill c w ∈ costs := mem_image_of_mem _ hw'
    have hn : costs.Nonempty := ⟨_,h⟩
    have hm : ∀ t ∈ costs, bill c w ≤ t := by
      intro t ht
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
      obtain ⟨hu',hcov'⟩ := mem_filter.mp hu
      exact heq.symm.trans_le (weak hf (vectors_nonnegative hu') hcov')
    unfold best
    dsimp only
    split
    · exact ((min'_eq_iff costs hn _).mpr ⟨h,hm⟩).symm
    next hx => exact (hx hn).elim
  exact ⟨n,(f,w),mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_vectors hf.1 (le_max_left _ _),hf⟩,heq.trans hb⟩,
      mem_filter.mpr ⟨hw',hw,hb⟩⟩⟩

/-- Finite set of all optimal primal-dual witnesses at the first successful
grid size. Negative capacities are outside the specification. -/
def optimize (hc : ∀ i, 0 ≤ c i) : Finset ((↥R → ℚ) × (E → ℚ)) :=
  if h : ∅ ∈ R then ∅ else answers R c (Nat.find (termination R c hc h))

theorem total (hc : ∀ i, 0 ≤ c i) :
    (optimize R c hc).Nonempty ↔ ∅ ∉ R := by
  unfold optimize
  split
  next h => simp [h]
  next h => exact iff_of_true (Nat.find_spec (termination R c hc h)) h

theorem sound (hc : ∀ i, 0 ≤ c i) {p : (↥R → ℚ) × (E → ℚ)} (hp : p ∈ optimize R c hc) :
    Optimal c p.2 p.1 := by
  unfold optimize at hp
  split at hp
  · simp at hp
  · exact answer_spec R c hp

/-- Nonminimal supports are redundant in nonnegative covering problems. -/
def essential := R.filter (fun S => ∀ T ∈ R, T ⊆ S → S = T)

theorem find_row {S : Finset E} (hs : S ∈ R) :
    ∃ T ∈ essential R, T ⊆ S := by
  obtain ⟨T,ht,hm⟩ := exists_min_image (R.filter (· ⊆ S)) Finset.card
    ⟨S,mem_filter.mpr ⟨hs,Subset.refl _⟩⟩
  obtain ⟨hr,he⟩ := mem_filter.mp ht
  exact ⟨T,mem_filter.mpr ⟨hr,fun U hu hu' => (eq_of_subset_of_card_le hu'
    (hm _ (mem_filter.mpr ⟨hu,hu'.trans he⟩))).symm⟩,he⟩

theorem cover_essential {w : E → ℚ} (hw : ∀ x, 0 ≤ w x) :
    Covers (essential R) w ↔ Covers R w := by
  constructor
  · intro h S hs
    obtain ⟨T,ht,he⟩ := find_row R hs
    exact (h T ht).trans (sum_le_sum_of_subset_of_nonneg he (fun x _ _ => hw x))
  · exact fun h S hs => h _ (mem_filter.mp hs).1

theorem hits_essential {X : Finset E} : Hits (essential R) X ↔ Hits R X := by
  constructor
  · intro h S hs
    obtain ⟨T,ht,he⟩ := find_row R hs
    obtain ⟨x,hx,hx'⟩ := h T ht
    exact ⟨x,he hx,hx'⟩
  · exact fun h S hs => h _ (mem_filter.mp hs).1

end Directed.Rational
