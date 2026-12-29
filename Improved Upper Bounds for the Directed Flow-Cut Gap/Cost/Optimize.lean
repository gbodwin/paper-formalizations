import Cost.Advance
namespace Directed.Serial
open Finset Difference
variable {N : Type} [Fintype N] [LinearOrder N] {K W : ℕ}
    {A : N → N → Word} {c : N → N → ℚ} {d : N → ℚ}

structure Report (N : Type) where
  words : N → N → Word
  arcs : Arcs N
  gates : ℕ
  paths : ℕ

def execute (u : N → N → Word) : Arcs N → Report N
 | [] => ⟨u,[],0,0⟩
 | (a,b)::t =>
    let z := execute u t
    let w := advance z.arcs a b (Fintype.card N) z.words
    let m := mask w.1
    let p := (find m.1 z.arcs a b).getD []
    ⟨w.1,edit m.1 b a p z.arcs,z.gates+w.2.1+m.2,z.paths+w.2.2+1⟩

def jobFee (r W : ℕ) := r*stride r W + r^2*(2*W)

theorem execute_spec (hk : 0 < K) (s : Stored K W c d A) (e : Space K W c) (fit : Fits c d)
    (l : Arcs N) :
    let z := execute A l
    Stored K W c (optimize c d l).1 z.words ∧ z.arcs = (optimize c d l).2 ∧
      z.gates ≤ l.length*jobFee (Fintype.card N) W ∧ z.paths = queries c d l := by
  induction l with
  | nil => simp [execute,optimize,s,queries]
  | cons j t ih =>
    obtain ⟨a,b⟩ := j
    obtain ⟨v,p,r,q⟩ := ih
    obtain ⟨f,h,_⟩ := sound fit t
    obtain ⟨st,k,eq⟩ := advance_spec hk v e f h a b (Fintype.card N)
    obtain ⟨me,mg⟩ := mask_spec st hk
    simp only [execute,optimize,p,me,find_eq,edit_eq,List.length_cons,Nat.succ_mul t.length,
      queries,q,eq]
    refine ⟨st,trivial,?_,trivial⟩
    rw [Nat.add_assoc]
    exact Nat.add_le_add r (Nat.add_le_add k mg)

def load (K W : ℕ) (c : N → N → ℚ) (d : N → ℚ) :=
  square (fun i j => pack W (ticks K (slack c d i j)))

theorem load_spec (e : Space K W c) (fit : Fits c d)
    (fc : ∀ i j, Whole K (c i j)) (fd : ∀ i, Whole K (d i)) :
    Stored K W c d (load K W c d) := by
  intro i j
  have g : Whole K (slack c d i j) := ((fd i).add (fc i j)).sub (fd j)
  have exactVal := exact_ticks g (sub_nonneg.mpr (fit i j))
  have lim : ticks K (slack c d i j) < 2^W := by
    apply (Nat.cast_lt (α:=ℚ)).mp
    rw [exactVal,Nat.cast_pow,Nat.cast_ofNat]
    exact (room e fit i j).2
  rw [load,square_eq]
  exact ⟨(pack_spec lim).1, by rw [(pack_spec lim).2,exactVal]⟩
end Directed.Serial
