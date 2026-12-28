import SparseV1.Columns
import SparseV1.Order
import SparseV1.Final
namespace SparseV1.Rail
open SimpleGraph Finset Original
attribute [local instance] Classical.propDecidable
variable {B q : ℕ} (hq : 5 ≤ q)

/-- In the empty-demand branch of the printed algorithms one can take
T empty, hence no terminal edges and the empty subset graph. -/
structure EmptyRun (B q : ℕ) (hq : 5 ≤ q) : Prop where
  vertices : Fintype.card (V B q) = B*q
  pack : Clustering (input B q) q (cols B q)
  full : ∀ x : V B q, x ∈ area (cols B q)
  select : ∀ x y : V B q, ∃ f : ℕ → V B q, ∃ l, Geo f 0 l ∧ f 0 = x ∧ f l = y
  consistent : ∀ (f g : ℕ → V B q) a b c d, Geo f a b → Geo g c d →
    f a = g c → f b = g d → a ≤ b → c ≤ d → seg f a b = seg g c d
  nested : Catalogue (input B q) (paths B q q) q
  loop : History (paths B q q) (cols B q) 1 (strips hq B)
  terminal : Stopped (paths B q q) (cols B q) (strips hq B) 1
  greedy : ∀ s : ℕ, 2 ≤ s → TwoPhases (input B q) (base B q) s
  linear : (base B q).edgeFinset.card ≤ 2 * Fintype.card (V B q)
  stripEdges : ∀ P ∈ strips hq B, ∀ x ∈ P, ∀ y ∈ P,
    (input B q).Adj x y → (base B q).Adj x y
  skip : ∀ (f : ℕ → V B q) a b, Geo f a b →
    2 * (meet (strips hq B) (seg f a b)).card < q ∧
      (meet (clean (cols B q) (strips hq B)) (seg f a b)).card < q
  unitWeights : ∀ x y, weighted (input B q) (base B q) x y = (base B q).edist x y

theorem unitWeights {U : Type*} {G H : SimpleGraph U} (h : H ≤ G) (x y : U) :
    weighted G H x y = H.edist x y := by
  have one (p : H.Walk x y) : weight G p = (p.length : ℕ∞) := by
    induction p with
    | nil => simp [weight]
    | cons a _ ih => rw [weight,ih,edist_eq_one_iff_adj.mpr (h a),Walk.length_cons,Nat.cast_succ,add_comm]
  unfold weighted
  simp_rw [one]
  rfl

theorem run (B : ℕ) : EmptyRun B q hq := by
  refine ⟨by simp [V],clustering hq B,covered,?_,fun _ _ _ _ _ _ => coherent,
    catalogue B q q,all_strips hq B,stopped hq B,fun _ => order B hq,size hq,
    fun _ hp _ hx _ hy => retained hq hp hx hy,?_,unitWeights sub⟩
  · intro x y
    obtain ⟨f,hx,hy,t⟩ := track_exists (bot_le : (⊥ : SimpleGraph _) ≤ input B q)
      ((connected hq x y).mono sub)
    exact ⟨f,_,t,hx,hy⟩
  intro f a b t
  constructor
  · have := atMostTwo hq t;omega
  rw [no_clean];simp [meet];omega

/-- The concrete path witnessing both failures. Even k=1 suffices for
Lemma 2, and every shortest path with these endpoints has this trace. -/
def Loss (B q : ℕ) (hq : 5 ≤ q) : Prop :=
  ∃ (f : ℕ → V B q) (x y : V B q),
    f 0 = x ∧ f (B-1) = y ∧ Geo f 0 (B-1) ∧
    meet (strips hq B) (seg f 0 (B-1)) = ∅ ∧
    meet (clean (cols B q) (strips hq B)) (seg f 0 (B-1)) = ∅ ∧
    (input B q).edist x y = ↑(B-1) ∧
    (base B q).edist x y = ↑(2*(B-1)) ∧
    weighted (input B q) (base B q) x y = ↑(2*(B-1))

theorem loss (hB : 1 ≤ B) : Loss B q hq := by
  let ix := fun k : ℕ => (⟨min k (B-1),by omega⟩ : Fin B)
  let f := fun k => X hq (ix k)
  have t : Geo f 0 (B-1) := by
    constructor
    · intro i j _ hij hj
      have h := (row hq (ix i) (ix j) (by simp [ix];omega)).1
      simpa only [f,ix,min_eq_left hj,min_eq_left (hij.trans hj)] using h
    intro i j _ hij hj h
    have ne : f i ≠ f j := by
      intro he
      have h' := congrArg pos he
      simp [pos,f,ix,X] at h';omega
    have hn : ¬(⊥ : SimpleGraph (V B q)).Reachable (f i) (f j) := by
      simpa only [reachable_bot] using ne
    rw [edist_eq_top_of_not_reachable hn] at h
    have hr := ((connected hq (f i) (f j)).mono sub)
    exact (edist_ne_top_iff_reachable.mpr hr (top_unique h)).elim
  have he : (base B q).edist (f 0) (f (B-1)) = ↑(2*(B-1)) := by
    have hh := (row hq (ix 0) (ix (B-1)) (by simp [ix])).2
    simpa [f,ix] using hh
  refine ⟨f,_,_,rfl,rfl,t,?_,?_,by simpa using t.metric 0 (B-1) le_rfl (Nat.zero_le _) le_rfl,
    he,(unitWeights sub _ _).trans he⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro P hp
    obtain ⟨hP,x,hx,ha⟩ := mm.mp hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hP
    obtain ⟨k,_,rfl⟩ := mem_image.mp ha
    exact (in_rung hq hx).2 rfl
  rw [no_clean];simp [meet]
end SparseV1.Rail

namespace SparseV1.Rail
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable
variable {B q : ℕ} {hq : 5 ≤ q}

/-- Even allowing any demand construction per qualifying path, there are
no demands. Empty terminals and the empty sourcewise graph work for every
additive allowance, and the graph stays unchanged in both continuations. -/
theorem continuations (h : EmptyRun B q hq)
    (make : (ℕ → V B q) → ℕ → ℕ → Finset (V B q)) (r : ℕ) :
    let G := input B q
    let H := base B q
    let T : Finset (V B q) := ∅
    let U : SimpleGraph (V B q) := ⊥
    let Q := {A | ∃ f a b, Geo f a b ∧
      (q ≤ 2 * (meet (strips hq B) (seg f a b)).card ∨
        q ≤ (meet (clean (cols B q) (strips hq B)) (seg f a b)).card) ∧ A = make f a b}
    Q = ∅ ∧ (∀ A ∈ Q, ∃ x ∈ T, x ∈ A) ∧
    (∀ x y, G.Adj x y → ((∃ S ∈ strips hq B, x ∈ S ∧ y ∈ S) ∨
      (x ∉ area (cols B q) ∧ y ∉ area (cols B q))) → H.Adj x y) ∧
    (∀ x y, x ∈ T → y ∈ T → H.Adj x y) ∧
    U ≤ G ∧ U.edgeFinset.card = 0 ∧
    (∀ x ∈ T, ∀ y, G.edist x y ≤ U.edist x y ∧ U.edist x y ≤ G.edist x y + r) ∧
    H ⊔ U = H := by
  intro G H T U Q
  have empty : Q = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro A ⟨f,a,b,t,hits,_⟩
    have := h.skip f a b t
    omega
  refine ⟨empty,by simp [empty],?_,by simp [T],bot_le,by simp [U],by simp [T],sup_bot_eq H⟩
  rintro x y he (⟨S,hS,hx,hy⟩ | ⟨hx,_⟩)
  · exact h.stripEdges S hS x hx y hy he
  exact (hx (h.full x)).elim
end SparseV1.Rail
