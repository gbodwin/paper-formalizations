import Ledger.Good

namespace VeryFaulty.Unit.Identify.Greedy
open Finset
variable {d b : ℕ} {G U H W : Finset (Fin d)}

def band (b : ℕ) (i : Fin d) :=
  univ.filter fun j : Fin d => radius j ≤ radius i + b ∧ radius i ≤ radius j + b

theorem self (i : Fin d) (b : ℕ) : i ∈ band b i := by simp [band]

/-- Overwriting the whole band after the first good label erases it. -/
theorem overwrite (i : Fin d) (b : ℕ) : ({i} : Finset _) \ band b i = ∅ := by
  ext j
  simp only [mem_sdiff,mem_singleton,notMem_empty,iff_false]
  rintro ⟨rfl,h⟩
  exact h (self _ _)

/-- G consists of retained good leaves, U of unlabelled leaves.
The other leaves are bad. No order of selection is imposed. -/
inductive Run (b : ℕ) : Finset (Fin d) → Finset (Fin d) → Finset (Fin d) → ℕ → Prop
  | done (G : Finset (Fin d)) : Run b G ∅ G 0
  | step {G U H : Finset (Fin d)} {n : ℕ} {i : Fin d} : i ∈ U → Run b (insert i G) (U \ band b i) H n → Run b G U H (n+1)

structure Inv (b : ℕ) (G U : Finset (Fin d)) : Prop where
  spacing : ∀ x ∈ G, ∀ y ∈ G, x ≠ y →
    radius x + (b+1) ≤ radius y ∨ radius y + (b+1) ≤ radius x
  remaining : ∀ x, x ∈ U ↔ ∀ i ∈ G, x ∉ band b i

theorem next {i : Fin d} (h : Inv b G U) (hi : i ∈ U) :
    Inv b (insert i G) (U \ band b i) := by
  have out (y) (hy : y ∈ G) := (h.remaining i).mp hi y hy
  constructor
  · intro x hx y hy ne
    rcases mem_insert.mp hx with ex|hx1 <;> rcases mem_insert.mp hy with ey|hy1
    · exact (ne (ex.trans ey.symm)).elim
    · subst x; have := out y hy1; simp [band] at this; omega
    · subst y; have := out x hx1; simp [band] at this; omega
    · exact h.spacing _ hx1 _ hy1 ne
  · intro x
    simp only [mem_sdiff,h.remaining,forall_mem_insert,and_comm]

theorem smaller {i : Fin d} (hi : i ∈ U) (b : ℕ) : (U \ band b i).card < U.card :=
  card_lt_card ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hi)).2 (self _ _)⟩

theorem finish (b : ℕ) (G U : Finset (Fin d)) :
    ∃ H n, Run b G U H n := by
  by_cases e : U = ∅
  · subst U; exact ⟨_,_,.done G⟩
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr e
  have := smaller hi b
  obtain ⟨H,n,r⟩ := finish b (insert i G) (U \ band b i)
  exact ⟨H,_,.step hi r⟩
termination_by U.card

theorem invariant {n : ℕ} (r : Run b G U H n) (h : Inv b G U) :
    Inv b H ∅ ∧ n ≤ U.card ∧ H.card = G.card+n := by
  induction r with
  | done => exact ⟨h,Nat.zero_le _,rfl⟩
  | @step G U H n i hi _ ih =>
    have ne : i ∉ G := fun m => (h.remaining _).mp hi i m (self _ _)
    obtain ⟨inv,bound,c⟩ := ih (next h hi)
    rw [card_insert_of_notMem ne] at c
    have := smaller hi b
    exact ⟨inv,by omega,by omega⟩

theorem complete (hd : 0 < d) {n : ℕ} (r : Run b ∅ univ H n) :
    n = H.card ∧ n ≤ d ∧ d ≤ H.card * (2*b+1) ∧ H.card * (b+1) ≤ 3*d+b+1 ∧
    ∀ i : ↥H, Selected (tree d \ cut i.val) (root hd) (fun x : ↥H => leaf x.val)
      i (radius i.val) (b+1) := by
  obtain ⟨inv,bound,c⟩ := invariant r ⟨by simp,by simp⟩
  have apart : Spaced (fun x : ↥H => x.val) (b+1) :=
    fun x y ne => inv.spacing x x.property y y.property (fun e => ne (Subtype.ext e))
  have cover (a : Fin d) : ∃ i : ↥H, radius a ≤ radius i.val + b ∧ radius i.val ≤ radius a + b := by
    by_contra! bad
    refine notMem_empty a ((inv.remaining _).mpr ?_)
    intro i hi h
    obtain ⟨p,q⟩ := (mem_filter.mp h).2
    have := bad ⟨i,hi⟩
    simp only at this
    omega
  have counts := Identify.count _ apart cover
  rw [Fintype.card_coe] at counts
  simp only [card_univ,Fintype.card_fin,card_empty,zero_add] at bound c
  exact ⟨c.symm,bound,counts.1,counts.2,lemmaB7 hd _ apart⟩
end VeryFaulty.Unit.Identify.Greedy
