import Cost.Update
import Cost.Dynamic
namespace Directed.Serial
open Finset Difference Program
variable {N : Type} [Fintype N] [LinearOrder N] {K W : ℕ}
    {A : N → N → Word} {c : N → N → ℚ} {d : N → ℚ}

def square {X : Type} (g : N → N → X) :=
  let ids := univ.sort (· ≤ ·)
  (cache ids fun i => (cache ids (g i)).read).read

theorem square_eq {X : Type} (g : N → N → X) : square g = g := by
  simp only [square,cache_eq]

def visits (t : N → N → ℕ) := ∑ i, ∑ j, t i j

omit [LinearOrder N] in
theorem visits_le {t : N → N → ℕ} {p : ℕ} (h : ∀ i j, t i j ≤ p) :
    visits t ≤ Fintype.card N^2*p := by
  apply (sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => h i j))).trans_eq
  simp [sq,mul_assoc]

def refresh (A : N → N → Word) (S : Finset N) :=
  let z := gap A S
  let t := square (fun i j => update S z.1 i j (A i j))
  (fun i j => (t i j).1,z.2 + visits (fun i j => (t i j).2))

theorem refresh_spec (s : Stored K W c d A) (e : Space K W c) {S : Finset N}
    (fit : Fits c (shift c d S)) {a b : N} (aa : a ∈ S) (bb : b ∉ S) :
    Stored K W c (shift c d S) (refresh A S).1 ∧ (refresh A S).2 ≤ Fintype.card N^2*(14*W) := by
  obtain ⟨l,r,t⟩ := gap_spec s S aa bb
  simp only [refresh,square_eq]
  refine ⟨updated e s fit _ l r,?_⟩
  have q := visits_le (fun i j => update_fee S _ i j _ (s i j).1 l)
  exact (Nat.add_le_add t q).trans_eq (by ring)

def mask (A : N → N → Word) :=
  let t := square (fun i j => below (A i j) 0)
  (fun i j => (t i j).1,visits (fun i j => (t i j).2))

def tightBits (c : N → N → ℚ) (d : N → ℚ) :=
  fun i j => decide (d j = d i+c i j)

theorem mask_spec (s : Stored K W c d A) (hk : 0 < K) :
    (mask A).1 = tightBits c d ∧ (mask A).2 ≤ Fintype.card N^2*(2*W) := by
  simp only [mask,square_eq]
  constructor
  · funext i j
    apply Bool.eq_iff_iff.mpr
    rw [(below_spec ..).1,pow_zero,Nat.lt_one_iff,tightBits,decide_eq_true_eq]
    have eq := (s i j).2
    unfold slack at eq
    have h : (0:ℚ) < K := by positivity
    constructor
    · intro z
      rw [z,Nat.cast_zero] at eq
      exact (sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_right h.ne')).symm
    intro z
    rw [z,sub_self,zero_mul] at eq
    exact_mod_cast eq
  apply visits_le
  intro i j
  exact (below_spec _ _).2.trans_eq (by rw [(s i j).1])

def edge (M : N → N → Bool) (D : Arcs N) (a b : N) := M a b = true ∨ (b,a) ∈ D
instance (M : N → N → Bool) (D : Arcs N) : DecidableRel (edge M D) := by
  unfold edge; infer_instance

def find (M : N → N → Bool) (D : Arcs N) (a b : N) :=
  (layer (edge M D) b (Fintype.card N)).1 a

theorem find_eq (D : Arcs N) (a b : N) :
    find (tightBits c d) D a b = route c d D a b := by
  have eq : edge (tightBits c d) D = link c d D := by
    funext i j; simp [edge,tightBits,link]
  unfold find route best
  rw [layer_eq]
  congr 1

def seen (M : N → N → Bool) (D : Arcs N) (a : N) :=
  univ.filter (fun b => (find M D a b).isSome)

theorem seen_eq (D : Arcs N) (a : N) :
    seen (tightBits c d) D a = reach c d D a := by simp only [seen,reach,find_eq]

def change (M : N → N → Bool) (D : Arcs N) (a b : N) :=
  if M a b then (a,b)::D else D.erase (b,a)
def edit (M : N → N → Bool) (b : N) : N → List N → Arcs N → Arcs N
 | a,[],D => if a=b then D else change M D a b
 | a,v::l,D => edit M b v l (change M D a v)

omit [Fintype N] in
theorem edit_eq (D : Arcs N) (b a : N) (l : List N) :
    edit (tightBits c d) b a l D = walk c d b a l D := by
  induction l generalizing a D with
  | nil => simp [edit,change,tightBits,walk,move]
  | cons v l ih => simp [edit,ih,walk,change,move,tightBits]
end Directed.Serial
