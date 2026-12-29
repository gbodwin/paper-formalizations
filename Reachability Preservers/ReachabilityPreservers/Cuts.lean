import ReachabilityPreservers.Approx
namespace ReachabilityPreservers.Thin
open Finset Search
variable {V : Type*} [DecidableEq V] [Fintype V] {G A H P : Graph V} {s t v : V}

def cut (G : Graph V) (T U : Finset V) :=
  G.filter (fun e => e.1 ∈ U ∧ e.2 ∈ T ∧ e.2 ∉ U)

def side (G A : Graph V) (p : V × V) := middle G p ∩ fromNode A p.1

def witness (G A : Graph V) (p : V × V) :=
  cut G (middle G p) (side G A p)

def Miss (A C : Graph V) := ∀ e ∈ A, e ∉ C

theorem misses (G A : Graph V) (p : V × V) : Miss A (witness G A p) := by
  intro e h c
  obtain ⟨_,l,r,m⟩ := mem_filter.mp c
  have z := from_spec A p.1 e.1 |>.mp (mem_inter.mp l).2
  exact m (mem_inter.mpr ⟨r,(from_spec _ _ _).mpr (z.tail h)⟩)

theorem cross (sub : H ⊆ G) (r : Reach H s v) (last : Reach G v t)
    (bad : ¬Reach A s v) : ∃ e ∈ H, e ∈ witness G A (s,t) := by
  induction r with
  | refl => exact (bad .refl).elim
  | @tail a b p e ih =>
    have h : Reach G a t := (show Reach G a b from .single (sub e)).trans last
    by_cases m : Reach A s a
    · have u : a ∈ middle G (s,t) := by
        rw [middle_eq]
        exact mem_via.mpr ⟨liftReach sub p,h⟩
      have w : b ∈ middle G (s,t) := by
        rw [middle_eq]
        exact mem_via.mpr ⟨(liftReach sub p).tail (sub e),last⟩
      exact ⟨(a,b),e,mem_filter.mpr ⟨sub e,mem_inter.mpr ⟨u,(from_spec _ _ _).mpr m⟩,w,
        fun j => bad ((from_spec _ _ _).mp (mem_inter.mp j).2)⟩⟩
    exact ih h m

def uncovered (G P A : Graph V) (k : ℕ) :=
  P.filter fun p => (middle G p).card < k ∧ p.2 ∈ fromNode G p.1 ∧ p.2 ∉ fromNode A p.1

theorem covered (sub : A ⊆ G) (k : ℕ) (h : uncovered G P A k = ∅) : ThinOK G P A k := by
  refine ⟨sub,fun p hp size r => ?_⟩
  by_contra z
  have m : p ∈ uncovered G P A k := mem_filter.mpr ⟨hp,by rwa [middle_eq],
    (from_spec _ _ _).mpr r,fun l => z ((from_spec _ _ _).mp l)⟩
  simp [h] at m

theorem touches {p : V × V} {k : ℕ} (opt : Preserves G H P) (bad : p ∈ uncovered G P A k) :
    ∃ e ∈ H, e ∈ witness G A p := by
  obtain ⟨m,_,r,z⟩ := mem_filter.mp bad
  exact cross opt.1 (opt.2 p m ((from_spec _ _ _).mp r)) .refl
    (fun h => z ((from_spec _ _ _).mpr h))

/-- Only for counting. Detection uses reachability and never lists this family. -/
def family (G P : Graph V) (k : ℕ) : Finset (Graph V) :=
  (P.filter (fun p => (middle G p).card < k)).biUnion fun p =>
    (middle G p).powerset.image (cut G (middle G p))

theorem count_family (G P : Graph V) (k : ℕ) :
    (family G P k).card ≤ P.card*2^k := by
  unfold family
  apply card_biUnion_le.trans
  apply le_trans (b := ∑ _p ∈ P.filter (fun p => (middle G p).card < k), 2^k)
  · apply sum_le_sum
    intro p h
    apply card_image_le.trans
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (mem_filter.mp h).2.le
  rw [sum_const,Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_filter_le _ _)

theorem belongs {p : V × V} {k : ℕ} (bad : p ∈ uncovered G P A k) :
    witness G A p ∈ family G P k := by
  obtain ⟨m,h,_⟩ := mem_filter.mp bad
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨m,h⟩,mem_image.mpr
    ⟨_,mem_powerset.mpr inter_subset_left,rfl⟩⟩

end ReachabilityPreservers.Thin
