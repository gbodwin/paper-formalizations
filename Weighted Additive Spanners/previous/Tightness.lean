import WeightedAdditive
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-! Page 3, after Theorem 2. Sharp worst-case edge scale and the
least demand scale capable of forcing it. -/
open Finset Sum Independent
open scoped Classical
noncomputable section
namespace WA.Tightness

abbrev Coord (q : ℕ) := ZMod q × ZMod q
abbrev Vertex (q : ℕ) := Coord q ⊕ Coord q
abbrev Flag (q : ℕ) := ZMod q × Coord q
variable {q : ℕ}

def OnLine (p l : Coord q) : Prop := p.2 = l.1 * p.1 + l.2

def demand (a : Flag q) : Vertex q × Vertex q :=
  (inl (a.1, a.2.1 * a.1 + a.2.2), inr a.2)

def edge (a : Flag q) : Sym2 (Vertex q) := s((demand a).1, (demand a).2)

theorem demand_injective : Function.Injective (demand (q := q)) := by
  rintro ⟨x,m,b⟩ ⟨y,k,c⟩ h
  simp [demand] at h
  exact Prod.ext h.1.1 (Prod.ext h.2.1 h.2.2)

theorem edge_injective : Function.Injective (edge (q := q)) := by
  intro a b h
  rcases Sym2.eq_iff.mp h with h|h
  · exact demand_injective (Prod.ext h.1 h.2)
  · cases h.1

variable [NeZero q]
def demands (q : ℕ) [NeZero q] := (univ : Finset (Flag q)).image demand

def graph (q : ℕ) [NeZero q] : Graph (Vertex q) where
  E := (univ : Finset (Flag q)).image edge
  w := fun _ => 1
  W := 1
  nonneg := zero_le_one
  pos := fun _ _ => zero_lt_one
  bound := fun _ _ => le_rfl

theorem counts (q : ℕ) [NeZero q] :
    Fintype.card (Vertex q) = 2*q^2 ∧ #(demands q) = q^3 ∧ #(graph q).E = q^3 := by
  simp only [Vertex, Coord, Fintype.card_sum, Fintype.card_prod, ZMod.card, demands, graph,
    card_image_of_injective _ demand_injective, card_image_of_injective _ edge_injective,
    card_univ, Flag]
  constructor
  · ring
  constructor <;> ring

theorem fromPoint {p : Coord q} {v : Vertex q} (e : s(inl p,v) ∈ (graph q).E) :
    ∃ l, v = inr l ∧ OnLine p l := by
  obtain ⟨⟨x,l⟩,_,h⟩ := mem_image.mp e
  rcases Sym2.eq_iff.mp h with h|h
  · rw [← h.2, ← Sum.inl.inj h.1]
    exact ⟨l,rfl,rfl⟩
  · cases h.2

theorem fromLine {l : Coord q} {v : Vertex q} (e : s(inr l,v) ∈ (graph q).E) :
    ∃ p, v = inl p ∧ OnLine p l := by
  obtain ⟨⟨x,k⟩,_,h⟩ := mem_image.mp e
  rcases Sym2.eq_iff.mp h with h|h
  · cases h.1
  · rw [← h.1, ← Sum.inr.inj h.2]
    exact ⟨_,rfl,rfl⟩

theorem unit_of_ne {z : ZMod q} (prime : q.Prime) (hz : z ≠ 0) : IsUnit z := by
  have h : ¬q ∣ z.val := by
    intro h
    exact hz ((ZMod.natCast_zmod_val z).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime, Nat.coprime_comm]
  exact prime.coprime_iff_not_dvd.mpr h

theorem rectangle (prime : q.Prime) {p r l k : Coord q}
    (h : OnLine p l) (a : OnLine p k) (b : OnLine r k) (c : OnLine r l) :
    p = r ∨ k = l := by
  unfold OnLine at *
  by_cases same : p.1 = r.1
  · exact .inl (Prod.ext same (by rw [h,c,same]))
  have eq : k.1 * (p.1 - r.1) = l.1 * (p.1 - r.1) := by
    rw [mul_sub,mul_sub]
    exact (by rw [← add_sub_add_right_eq_sub _ _ k.2, ← a, ← b,
      ← add_sub_add_right_eq_sub (l.1 * p.1) _ l.2, ← h, ← c])
  have slope := (unit_of_ne prime (sub_ne_zero.mpr same)).mul_right_cancel eq
  rw [slope] at a
  exact .inr (Prod.ext slope (add_left_cancel (a.symm.trans h)))

variable {H : Ed (Vertex q)} {u v : Vertex q} {t : ℝ}

theorem walk_nonneg (w : Walk (graph q).w H u v t) : 0 ≤ t := by
  induction w with
  | empty => exact le_rfl
  | cons _ _ ih => exact add_nonneg zero_le_one ih

theorem zero_walk (w : Walk (graph q).w H u v t) (le : t ≤ 0) : u = v := by
  cases w with
  | empty => rfl
  | cons _ w =>
    simp only [graph] at le
    linarith [walk_nonneg w]

/-- A walk of cost at most three between incident endpoints must use their
edge. This includes immediate backtracks and permits repeated vertices. -/
theorem forced (prime : q.Prime) (sub : H ⊆ (graph q).E) {p l : Coord q}
    (h : OnLine p l) (w : Walk (graph q).w H (inl p) (inr l) t) (le : t ≤ 3) :
    s(inl p,inr l) ∈ H := by
  cases w with
  | cons e w =>
    obtain ⟨k,rfl,a⟩ := fromPoint (sub e)
    cases w with
    | empty => exact e
    | cons f w =>
      obtain ⟨r,rfl,b⟩ := fromLine (sub f)
      cases w with
      | cons g w =>
        simp only [graph] at le
        obtain rfl := zero_walk w (by linarith)
        obtain ⟨l',he,c⟩ := fromPoint (sub g)
        obtain rfl := Sum.inr.inj he
        rcases rectangle prime h a b c with rfl|rfl
        · exact g
        · exact e

theorem all_edges (prime : q.Prime)
    (sp : Spans (graph q) H (demands q) (2 * (graph q).W)) : H = (graph q).E := by
  refine Subset.antisymm sp.1 ?_
  intro e he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  have e : edge a ∈ (graph q).E := mem_image_of_mem _ ha
  have w : Walk (graph q).w (graph q).E (demand a).1 (demand a).2 (1 + 0) :=
    .cons e (.empty _)
  obtain ⟨t,ht,walk⟩ := (equivalent.mp sp).2 (demand a) (mem_image_of_mem _ ha) _ w
  exact forced prime sp.1 rfl walk (by simp only [graph] at ht; linarith)

/-- Exact edge scale on the witnesses, in both variables. -/
theorem tight (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : Graph V) (P : Finset (V × V)),
      N < Fintype.card V ∧ G.W = 1 ∧
      (∀ v, s(v,v) ∉ G.E) ∧ (∀ e ∈ G.E, G.w e = 1) ∧
      Fintype.card V ^ 3 = 8 * #P ^ 2 ∧
      #G.E = #P ∧ (∀ H, Spans G H P (2 * G.W) ↔ H = G.E) ∧
      ∀ H, Spans G H P (2 * G.W) →
        8 * #H^2 = Fintype.card V ^ 3 ∧
        (2 * #H)^3 = Fintype.card V ^ 3 * #P := by
  obtain ⟨q,hq,prime⟩ := Nat.exists_infinite_primes (N+1)
  let _ : NeZero q := ⟨prime.ne_zero⟩
  obtain ⟨nv,np,ne⟩ := counts q
  refine ⟨Vertex q,inferInstance,graph q,demands q,?_,rfl,?_,fun _ _ => rfl,?_,
    ne.trans np.symm,fun H => ⟨all_edges prime,?_⟩,?_⟩
  · rw [nv]
    have := Nat.le_self_pow (by decide : 2 ≠ 0) q
    omega
  · intro v e
    cases v with
    | inl p => obtain ⟨_,h,_⟩ := fromPoint e; cases h
    | inr l => obtain ⟨_,h,_⟩ := fromLine e; cases h
  · rw [nv,np]
    ring
  · rintro rfl
    exact spans_iff_walks.mpr ⟨Subset.rfl,fun _ _ _ h =>
      h.weaken (le_add_of_nonneg_right (mul_nonneg (by norm_num) (graph q).nonneg))⟩
  · intro H h
    rw [all_edges prime h,ne,nv,np]
    constructor <;> ring

variable {V : Type} [Fintype V]
local notation "n" => Fintype.card V

/-- Decreasing p below the threshold by an unbounded factor decreases
the necessary size by an unbounded factor. No asymptotic notation required. -/
theorem below (G : Graph V) (P : Finset (V × V)) (K : ℕ)
    (small : (9228*K)^6 * #P^2 ≤ n^3) :
    ∃ H, Spans G H P (2*G.W) ∧ (K * #H)^2 ≤ n^3 := by
  obtain ⟨H,h,b⟩ := theorem1 G P
  refine ⟨H,h,(Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp ?_⟩
  calc
    ((K * #H)^2)^3 = K^6 * (#H^3)^2 := by ring
    _ ≤ K^6 * ((9228*n)^3 * #P)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 2)
    _ = n^6 * ((9228*K)^6 * #P^2) := by ring
    _ ≤ n^6 * n^3 := Nat.mul_le_mul_left _ small
    _ = (n^3)^3 := by ring

/-- The demand threshold is a threshold for lower bounds only.
The same upper edge scale serves arbitrary demand sets. -/
theorem unrestricted (G : Graph V) :
    ∃ H, #H^2 ≤ 18^2 * n^3 ∧
      ∀ P : Finset (V × V), Spans G H P (2*G.W) := by
  obtain ⟨H,h,b⟩ := theorem10 G
  refine ⟨H,b.trans (by exact le_of_eq (by ring)),?_⟩
  exact fun _ => ⟨h.1,fun p _ => h.2 p (mem_univ _)⟩

/-- For all sufficiently large n, the all-pairs demand count exceeds any
fixed multiple of the threshold, while the edge upper bound still holds. -/
theorem larger (G : Graph V) (A : ℕ) (large : A^2 < n) :
    ∃ (P : Finset (V × V)) (H : Ed V), A^2 * n^3 < #P^2 ∧
      #H^2 ≤ 18^2 * n^3 ∧ Spans G H P (2*G.W) := by
  obtain ⟨H,b,h⟩ := unrestricted G
  refine ⟨univ,H,?_,b,h univ⟩
  have pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) large
  rw [card_univ, Fintype.card_prod]
  exact (Nat.mul_lt_mul_of_pos_right large (pow_pos pos 3)).trans_eq (by ring)

end WA.Tightness
