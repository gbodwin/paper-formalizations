import VFTEmulators.Deferred
namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section

abbrev Charges (V : Type*) := List (Sym2 V) → Sym2 V → V × V → ℕ
abbrev Ledger (V : Type*) := List (Sym2 V) × (V × V → ℕ)

variable {V : Type*} [DecidableEq V] [Fintype V] {G : Graph V}
  {w : Weight V} {f t T : ℕ} {a : Charges V} {e : Sym2 V} {s : Ledger V}

def needed (G : Graph V) (w : Weight V) (f t T : ℕ) (s : Ledger V) (e : Sym2 V) :=
  ∃ x y F, s(x,y) = e ∧ Adj G x y ∧ forces G s.1.toFinset w f t x y F ∧
    mass G s.1.toFinset w s.2 t F x y < T

def book (a : Charges V) (s : Ledger V) (e : Sym2 V) : Ledger V :=
  (s.1 ++ [e],s.2 + a s.1 e)

open scoped Classical in
def revise (G : Graph V) (w : Weight V) (f t T : ℕ) (a : Charges V)
    (s : Ledger V) (e : Sym2 V) := if needed G w f t T s e then book a s e else s

def frozen (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f t T : ℕ) (a : Charges V) :=
  (schedule G W).foldl (revise G (undirected W) f t T a) ([],0)

inductive Recorded (G : Graph V) (w : Weight V) (f t T : ℕ) (a : Charges V) : Ledger V → Prop
  | start : Recorded G w f t T a ([],0)
  | add {s : Ledger V} {e : Sym2 V} : Recorded G w f t T a s →
      needed G w f t T s e → Recorded G w f t T a (book a s e)

theorem book_run (es : List (Sym2 V)) (h : Recorded G w f t T a s) :
    Recorded G w f t T a (es.foldl (revise G w f t T a) s) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
    rw [List.foldl_cons]
    apply ih
    unfold revise
    split
    · exact .add h (by assumption)
    exact h

theorem frozen_record (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f t T : ℕ) (a : Charges V) :
    Recorded G (undirected W) f t T a (frozen G W f t T a) := book_run _ .start

theorem book_inc (es : List (Sym2 V)) (s : Ledger V) (a : Charges V) :
    let out := es.foldl (revise G w f t T a) s
    s.1.toFinset ⊆ out.1.toFinset ∧ s.2 ≤ out.2 := by
  induction es generalizing s with
  | nil => exact ⟨Subset.rfl,le_rfl⟩
  | cons e es ih =>
    simp only [List.foldl_cons,revise]
    split
    · have h := ih (book a s e)
      refine ⟨Subset.trans ?_ h.1,le_trans ?_ h.2⟩
      · simp [book]
      intro p
      exact Nat.le_add_right _ _
    exact ih s

def resolved (G : Graph V) (w : Weight V) (f t T : ℕ) (s : Ledger V) (e : Sym2 V) :=
  ∀ F : Finset V, F.card ≤ f → ∀ x y, s(x,y) = e → x ∉ F → y ∉ F → Adj G x y →
    cost G s.1.toFinset w F x y ≤ t*w x y ∨ T ≤ mass G s.1.toFinset w s.2 t F x y

theorem resolved.mono {u : Ledger V} (h : resolved G w f t T s e)
    (inc : s.1.toFinset ⊆ u.1.toFinset) (cnt : s.2 ≤ u.2) : resolved G w f t T u e := by
  intro F hf x y eq hx hy g
  rcases h F hf x y eq hx hy g with short|many
  · exact .inl ((antitone inc _ F x y).trans short)
  exact .inr (many.trans ((sum_le_sum (fun i _ => cnt i)).trans
    (sum_le_sum_of_subset (useful_mono inc))))

theorem revise_resolves (ht : 0 < t) :
    resolved G w f t T (revise G w f t T a s e) e := by
  intro F hf x y eq hx hy g
  unfold revise
  split
  · left
    have step : (1 : ℝ≥0∞) ≤ t := by exact_mod_cast ht
    have kept : Adj (book a s e).1.toFinset x y := ⟨g.1,by simp [book,eq]⟩
    exact (edge _ hx hy kept).trans ((edge _ hx hy g).trans
      (le_mul_of_one_le_left zero_le step))
  · rename_i no
    by_cases h : cost G s.1.toFinset w F x y ≤ t*w x y
    · exact .inl h
    exact .inr (le_of_not_gt (fun lt => no ⟨x,y,F,eq,g,⟨hf,hx,hy,lt_of_not_ge h⟩,lt⟩))

theorem run_resolves (ht : 0 < t) (es : List (Sym2 V)) (mem : e ∈ es) :
    resolved G w f t T (es.foldl (revise G w f t T a) s) e := by
  induction es generalizing s with
  | nil => simp at mem
  | cons x es ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp mem with rfl|h
    · have m := book_inc (G := G) (w := w) (f := f) (t := t) (T := T)
        es (revise G w f t T a s e) a
      exact (revise_resolves ht).mono m.1 m.2
    exact ih h

theorem frozen_deferred (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f T : ℕ)
    (a : Charges V) (ht : 0 < t) :
    let out := frozen G W f t T a
    deferred G out.1.toFinset (undirected W) out.2 f t T := by
  intro out F hf x y hx hy g
  exact run_resolves ht (schedule G W) (((ordered G W).2.2 _).mpr g.2) F hf x y rfl hx hy g

end
end VFTEmulators
