import VFTEmulators.Expectation
import VFTEmulators.Alternating

namespace VFTEmulators
open Finset
noncomputable section
variable {B V : Type*} [DecidableEq V] [Fintype V] [DecidableEq B] [Fintype B]
  {k d f : ℕ}

local notation "M" => Fintype.card (V → Fin d)
local notation "N" => Fintype.card V

def parents (π : B → V) (e : Sym2 B) : Finset V :=
  {π (orientation e).1, π (orientation e).2}

omit [Fintype V] [DecidableEq B] [Fintype B] in
theorem parent_mem (π : B → V) {e : Sym2 B} {x : B} (h : x ∈ e) :
    π x ∈ parents π e := by
  rw [← orient_eq e] at h
  rcases Sym2.mem_iff.mp h with rfl | rfl <;> simp [parents]

def active (π : B → V) (c : Fin d) (w : V → Fin d) :=
  univ.filter fun x : B => w ∈ survive c {π x}

def retained (π : B → V) (c : Fin d) (F : Sym2 B → Finset V)
    (P : Sym2 B → Fin k → Finset (Finset V)) (e : Sym2 B) :=
  cleanEvent c (parents π e) (F e) (P e)

def split (G : Graph B) (π : B → V) (c : Fin d) (F : Sym2 B → Finset V)
    (P : Sym2 B → Fin k → Finset (Finset V)) (w : V → Fin d) :=
  G.filter fun e => w ∈ retained π c F P e

omit [DecidableEq B] in
theorem active_mean (π : B → V) (c : Fin d) :
    d * (∑ w, (active π c w).card) = Fintype.card B * M := by
  simpa only [pow_one,card_univ,active] using
    support_mean c (univ : Finset B) (fun b => {π b}) (k := 1) (fun _ _ => card_singleton _)

structure CleanBounds (G : Graph B) (π : B → V) (F : Sym2 B → Finset V)
    (P : Sym2 B → Fin k → Finset (Finset V)) (f d : ℕ) : Prop where
  two : ∀ e ∈ G, (parents π e).card = 2
  small : ∀ e ∈ G, (F e).card ≤ f
  dis : ∀ e ∈ G, Disjoint (F e) (parents π e)
  few : ∀ e ∈ G, ∀ j, 4*k*(P e j).card ≤ d^j.val
  nodes : ∀ e ∈ G, ∀ j, ∀ T ∈ P e j, T.card = (parents π e).card+j.val

variable {G : Graph B} {π : B → V} {F : Sym2 B → Finset V}
    {P : Sym2 B → Fin k → Finset (Finset V)} {rank : Sym2 B → ℕ}

omit [DecidableEq B] [Fintype B] in
theorem split_mean (c : Fin d) (hk : 0 < k) (hd : 4*f ≤ d)
    (h : CleanBounds G π F P f d) :
    G.card * M ≤ 2*d^2 * (∑ w, (split G π c F P w).card) := by
  unfold split
  rw [event_count G (retained π c F P),mul_sum]
  have le : ∀ e ∈ G, M ≤ 2*d^2*(retained π c F P e).card := by
    intro e he
    have a := lemma_3_7 c _ _ _ hk (h.small e he) hd (h.dis e he)
      (h.few e he) (h.nodes e he)
    rw [← fixed_support c (h.two e he)]
    exact (Nat.mul_le_mul_left _ a).trans_eq (by unfold retained; ring)
  simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum le

theorem mean_arithmetic {m n b d k r t q z : ℕ} (hd : 0 < d)
    (edges : m*z ≤ 2*d^2*r) (vertices : d*t = b*z)
    (count : r ≤ q + (k-1)*t) (buckets : 4*k*d*b ≤ m) (many : 4*n*d ≤ m) :
    n*z ≤ d*q := by
  have slack : 4*d^2*((k-1)*t) ≤ m*z := by
    calc
      _ = 4*(k-1)*d*(d*t) := by ring
      _ ≤ 4*k*d*(d*t) := by gcongr; omega
      _ = 4*k*d*b*z := by rw [vertices]; ring
      _ ≤ m*z := Nat.mul_le_mul_right _ buckets
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*d by omega)
  calc
    _ = 4*n*d*z := by ring
    _ ≤ m*z := Nat.mul_le_mul_right _ many
    _ ≤ 4*d*(d*q) := by
      have total := Nat.mul_le_mul_left (2*d^2) count
      nlinarith only [total,slack,edges]

theorem lemma_3_10 (c : Fin d) (hk : 0 < k) (hd : 4*f ≤ d)
    (h : CleanBounds G π F P f d) (hg : LoopFree G) (hw : Set.InjOn rank ↑G)
    (buckets : 4*k*d*Fintype.card B ≤ G.card) (many : 4*N*d ≤ G.card) :
    ∃ Q : (V → Fin d) → Finset (List (Sym2 B)), N*M ≤ d * (∑ w, (Q w).card) ∧
      ∀ w, ∀ p ∈ Q w, p.length = k ∧ p.Nodup ∧
        ∃ e x, Alternates (split G π c F P w) rank k e x p := by
  have pos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have included : ∀ w, ∀ e ∈ split G π c F P w, ∀ x ∈ e, x ∈ active π c w := by
    intro w e he x hx
    have ok := (mem_sdiff.mp (mem_filter.mp he).2).1
    refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro y hy
    rw [mem_singleton.mp hy]
    exact (mem_filter.mp ok).2 _ (parent_mem π hx)
  have per := fun w => active_starts (active π c w) (included w) hk
    (fun x y he => hg x y (mem_filter.mp he).1)
    (fun _ a _ b => hw (mem_filter.mp a).1 (mem_filter.mp b).1)
  choose Q hc good using per
  refine ⟨Q,mean_arithmetic pos (split_mean c hk hd h) (active_mean π c) ?_ buckets many,good⟩
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum (fun w _ => hc w)

end
end VFTEmulators
