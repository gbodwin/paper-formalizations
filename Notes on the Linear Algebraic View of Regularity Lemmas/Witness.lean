import Driver

/-! Carry the winning tuple alongside the original exact sketch. -/
namespace Certified
open Notes Sketch
variable {m n : ℕ}

def pick (A : Q m n) (k : ℕ) : List (List (Q m n)) → Q m n → ℕ → List (Q m n) →
    (Q m n × ℕ) × List (Q m n)
  | [], B, c, W => ((B,c),W)
  | L::Ls, B, c, W =>
    let P := fit A k L
    if dot B B < dot P P then pick A k Ls P (c+1) L else pick A k Ls B (c+1) W

def choose (A : Q m n) (k : ℕ) := pick A k (tuples m n k) 0 0 []

def Carries (k : ℕ) (B : Q m n) (W : List (Q m n)) :=
  W.length ≤ k ∧ (∀ M ∈ W, M ∈ rects m n) ∧
    ∀ K : Submodule ℝ (R m n), (∀ M ∈ W, embed M ∈ K) → embed B ∈ K

theorem pick_spec (A : Q m n) (k : ℕ) (Ls : List (List (Q m n))) (B : Q m n)
    (c : ℕ) (W : List (Q m n)) (h : Carries k B W) (hl : ∀ L ∈ Ls, L ∈ tuples m n k) :
    let w := pick A k Ls B c W
    w.1 = scan A k Ls B c ∧ Carries k w.1.1 w.2 := by
  induction Ls generalizing B c W with
  | nil => exact ⟨rfl,h⟩
  | cons L Ls ih =>
    obtain ⟨hL,ht⟩ := List.forall_mem_cons.mp hl
    obtain ⟨he,hm⟩ := mem_tuples.mp hL
    simp only [pick,scan]
    split
    · exact ih _ _ _ ⟨he.le,hm,fun K => fit_mem A K k L⟩ ht
    · exact ih _ _ _ h ht

theorem choose_spec (A : Q m n) (k : ℕ) :
    (choose A k).1 = oracle A k ∧ Carries k (choose A k).1.1 (choose A k).2 :=
  pick_spec A k _ _ _ _ ⟨Nat.zero_le _,by simp,fun K _ => by simp⟩ fun _ h => h

def record (A : Q m n) (e : ℚ) (f : ℕ → ℕ) :
    ℕ → ℕ → Q m n → Result m n × List (Q m n)
  | 0, i, B => (⟨i,B,0⟩,[])
  | fuel+1, i, B =>
    let w := choose (A-B) (f (steps f i))
    if dot w.1.1 w.1.1 ≤ e^2 * dot A A then (⟨i,B,w.1.2⟩,[])
    else
      let t := record A e f fuel (i+1) (B+w.1.1)
      (⟨t.1.index,t.1.sketch,w.1.2+t.1.tests⟩,w.2++t.2)

def traceSolve (A : Q m n) (e : ℚ) (f : ℕ → ℕ) :=
  record A e f (⌊1/e^2⌋₊ + 1) 0 0

theorem record_spec (A : Q m n) (e : ℚ) (f : ℕ → ℕ) (fuel i : ℕ) (B : Q m n) :
    let t := record A e f fuel i B
    t.1 = loop A e f fuel i B ∧ steps f i + t.2.length ≤ steps f t.1.index ∧
    (∀ M ∈ t.2, M ∈ rects m n) ∧
    ∀ K : Submodule ℝ (R m n), embed B ∈ K → (∀ M ∈ t.2, embed M ∈ K) →
      embed t.1.sketch ∈ K := by
  induction fuel generalizing i B with
  | zero => exact ⟨rfl,le_rfl,by simp [record],fun _ h _ => h⟩
  | succ fuel ih =>
    obtain ⟨he,hw⟩ := choose_spec (A-B) (f (steps f i))
    rw [he] at hw
    simp only [record,he,loop]
    split
    · exact ⟨rfl,le_rfl,by simp,fun _ h _ => h⟩
    · obtain ⟨heq,hc,hm,hs⟩ := ih (i+1) (B + (oracle (A-B) (f (steps f i))).1)
      refine ⟨by rw [heq],?_,?_,?_⟩
      · rw [List.length_append,← Nat.add_assoc]
        rw [steps] at hc
        exact (Nat.add_le_add_left hw.1 _ |> fun h => Nat.add_le_add_right h _).trans hc
      · intro M hM
        exact (List.mem_append.mp hM).elim (hw.2.1 M) (hm M)
      · intro K hb hk
        apply hs K
        · rw [embed_add]
          exact K.add_mem hb (hw.2.2 K fun M hm => hk _ (List.mem_append_left _ hm))
        · exact fun M hm => hk _ (List.mem_append_right _ hm)

theorem trace_spec (A : Q m n) (e : ℚ) (f : ℕ → ℕ) :
    let t := traceSolve A e f
    t.1 = solve A e f ∧ Carries (steps f t.1.index) t.1.sketch t.2 := by
  obtain ⟨he,hc,hm,hs⟩ := record_spec A e f (⌊1/e^2⌋₊ + 1) 0 0
  rw [steps,zero_add] at hc
  exact ⟨he,hc,hm,fun K => hs K (by simp)⟩
end Certified
