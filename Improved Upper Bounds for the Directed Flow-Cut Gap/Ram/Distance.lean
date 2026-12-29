import Ram.Scan
namespace Directed.Ram
open Finset Program Witness
variable {V : Type} [LinearOrder V] [Fintype V] (G : V → V → Prop) [DecidableRel G]

def ids (V : Type) [LinearOrder V] [Fintype V] := (univ : Finset V).sort (· ≤ ·)
@[simp] theorem ids_all (i : V) : i ∈ ids V := by simp [ids]
@[simp] theorem ids_size : (ids V).length = Fintype.card V := by simp [ids]

def initial (K : ℕ) (b a : V) := if a=b ∨ G a b then 0 else K

def relax (K : ℕ) (w d : V → ℕ) (a : V) (z : ℕ) : List V → ℕ
 | [] => z
 | i::t =>
   let u := relax K w d a z t
   if G a i then min (w i + d i) u else u

def labels (K : ℕ) (w : V → ℕ) (b : V) : ℕ → V → ℕ
 | 0 => initial G K b
 | k+1 => fun a => relax G K w (labels K w b k) a (initial G K b a) (ids V)

variable {G} {K : ℕ} {w d : V → ℕ} {a b i : V} {k z : ℕ}
omit [LinearOrder V] [Fintype V] in
theorem keep (l : List V) : relax G K w d a z l ≤ z := by
  induction l with
  | nil => exact le_rfl
  | cons x t ih => rw [relax]; split; exact (min_le_right ..).trans ih; exact ih

omit [LinearOrder V] [Fintype V] in
theorem via {l : List V} (m : i ∈ l) (e : G a i) :
    relax G K w d a z l ≤ w i + d i := by
  induction l with
  | nil => contradiction
  | cons x t ih =>
    rw [relax]
    rcases List.mem_cons.mp m with rfl|r
    · rw [ite_eq_left e]; exact min_le_left ..
    split
    · exact (min_le_right ..).trans (ih r)
    exact ih r

theorem label_base (w : V → ℕ) (b a : V) (k : ℕ) :
    labels G K w b k a ≤ initial G K b a := by
  cases k with
  | zero => exact le_rfl
  | succ k => rw [labels]; exact keep _

theorem label_top (w : V → ℕ) (b a : V) (k : ℕ) :
    labels G K w b k a ≤ K := by
  apply (label_base ..).trans
  unfold initial; split <;> omega

variable {u : V → ℚ}

theorem on_path {l : List V} (t : Trace G a b l) (h : l.length ≤ k)
    (eq : ∀ i, (w i:ℚ) = u i * K) :
    (labels G K w b k a:ℚ) ≤ len u l * K := by
  induction t generalizing k with
  | stay x =>
    have e := label_base (G:=G) (K:=K) w x x k
    simpa [initial,len] using (Nat.cast_le (α:=ℚ)).mpr e
  | @edge x y e =>
    have s := label_base (G:=G) (K:=K) w y x k
    simpa [initial,e,len] using (Nat.cast_le (α:=ℚ)).mpr s
  | @step x y j l e _ ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      rw [labels]
      apply (Nat.cast_le (α:=ℚ)).mpr (via (ids_all j) e) |>.trans
      rw [Nat.cast_add,eq,len,List.map_cons,List.sum_cons,add_mul]
      exact add_le_add le_rfl (ih (by simpa using h))

theorem over (nn : ∀ i, 0 ≤ u i) (e : G a i) : metric G u a b ≤ u i + metric G u i b := by
  rcases metric_spec G nn i b with t|⟨S,path,t⟩
  · rw [t]; apply le_trans _ (le_add_of_nonneg_left (nn i))
    unfold metric; split; exact le_rfl; exact min_le_left ..
  have x := metric_le nn (Can.step e (mem_insert_self i S) (path.mono (subset_insert i S)))
  rw [t]
  apply x.trans
  by_cases hi : i ∈ S
  · rw [insert_eq_of_mem hi]; exact le_add_of_nonneg_left (nn i)
  rw [sum_insert hi]
end Directed.Ram
