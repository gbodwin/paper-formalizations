import Directed.Paths

/-! A direct replacement for the interpolation step in Lemma 26. -/
namespace Directed.Witness
open Finset
variable {V K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Progress (d w : V → K) : K → List V → Prop
  | u, [] => 1 ≤ u
  | u, x::l => d x ≤ u ∧ Progress d w (d x + w x) l

def Spaced (d : V → K) (ε : K) : K → List V → Prop
  | _, [] => True
  | b, x::l => b ≤ d x ∧ d x ≤ 1 ∧ Spaced d ε (d x + ε) l

variable {d w : V → K} {l : List V} {b u ε B : K}

omit [IsStrictOrderedRing K] in
theorem Progress.mono {v : K} (h : Progress d w u l) (hu : u ≤ v) : Progress d w v l := by
  cases l with
  | nil => exact (show 1 ≤ u from h).trans hu
  | cons x l =>
    rw [Progress] at h ⊢
    exact ⟨h.1.trans hu,h.2⟩

theorem Spaced.upper (h : Spaced d ε b l) (he : b ≤ 1 + ε) :
    b + (l.length : K) * ε ≤ 1 + ε := by
  induction l generalizing b with
  | nil => simpa
  | cons x l ih =>
    rw [Spaced] at h
    have hi := ih h.2.2 (by linarith [h.2.1])
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [h.1]

variable [DecidableEq V]

def penalty (w : V → K) (D : Finset V) (x : V) := if x ∈ D then w x else 0

/-- The threshold b for the next selected vertex has b+B ≤ u, where
u accounts for the paid advances. Skipping a survivor pays nothing.
Only previously used vertices are charged to the deleted mass. -/
theorem thin (D : Finset V) (he : 0 ≤ ε) (_hB : 0 ≤ B)
    (hw : ∀ x ∈ l, 0 ≤ w x ∧ w x ≤ B) (hp : Progress d w u l) (hb : b+B ≤ u) :
    ∃ z : List V, z.Sublist l ∧ (∀ x ∈ z, x ∉ D) ∧ Spaced d ε b z ∧
      1 ≤ u + (l.map (penalty w D)).sum + (z.length : K) * (B + ε) := by
  induction l generalizing u b with
  | nil =>
    refine ⟨[],List.Sublist.refl _,by simp,by simp [Spaced],?_⟩
    simpa using (show 1 ≤ u from hp)
  | cons x l ih =>
    by_cases done : 1 ≤ u
    · have hnonneg : 0 ≤ ((x::l).map (penalty w D)).sum := by
        apply List.sum_nonneg
        intro t ht
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
        unfold penalty
        split
        · exact (hw y hy).1
        · exact le_rfl
      refine ⟨[],List.nil_sublist _,by simp,by simp [Spaced],?_⟩
      simpa only [List.length_nil,Nat.cast_zero,zero_mul,add_zero] using
        done.trans (le_add_of_nonneg_right hnonneg)
    rw [Progress] at hp
    have hx := hw x List.mem_cons_self
    have ht : ∀ y ∈ l, 0 ≤ w y ∧ w y ≤ B := fun y h => hw _ (List.mem_cons_of_mem _ h)
    by_cases used : x ∈ D
    · obtain ⟨z,hz,hfree,hstep,hi⟩ := ih (u := u + w x) (b := b) ht
        (hp.2.mono (by linarith [hp.1])) (by linarith)
      exact ⟨z,hz.cons _,hfree,hstep,by simp [penalty,used] at hi ⊢; linarith⟩
    by_cases below : d x < b
    · obtain ⟨z,hz,hfree,hstep,hi⟩ := ih ht (hp.2.mono (by linarith : d x + w x ≤ u)) hb
      exact ⟨z,hz.cons _,hfree,hstep,by simpa [penalty,used] using hi⟩
    obtain ⟨z,hz,hfree,hstep,hi⟩ := ih (u := u + (B+ε)) (b := d x + ε) ht
      (hp.2.mono (by linarith [hp.1])) (by linarith [hp.1])
    refine ⟨x::z,hz.cons_cons _,?_,?_,?_⟩
    · simpa only [List.forall_mem_cons] using And.intro used hfree
    · exact ⟨le_of_not_gt below,hp.1.trans (le_of_not_ge done),hstep⟩
    · simp [penalty,used] at hi ⊢
      linarith

/-- Quantitative length k is the number of gaps, so the retained sequence
has k+1 vertices. Both estimates use products and are valid over rationals. -/
theorem long_subsequence (D : Finset V) (he : 0 < ε) (hB : 0 ≤ B) (hsmall : B + ε ≤ 1/4)
    (hw : ∀ x ∈ l, 0 ≤ w x ∧ w x ≤ B) (hd : ∀ x, 0 ≤ d x)
    (hp : Progress d w 0 l) (hl : l.Nodup) (hused : ∑ x ∈ l.toFinset ∩ D, w x < 1/4) :
    ∃ (z : List V) (k : ℕ), z.Sublist l ∧ (∀ x ∈ z, x ∉ D) ∧ Spaced d ε 0 z ∧
      z.length = k+1 ∧ 1/2 ≤ (k:K) * (B+ε) ∧ (k:K) * ε ≤ 1 := by
  have hcost : (l.map (penalty w D)).sum < 1/4 := by
    rw [← List.sum_toFinset _ hl]
    change ∑ x ∈ l.toFinset, (if x ∈ D then w x else 0) < 1/4
    rw [sum_ite_mem]
    exact hused
  obtain ⟨z,hz,hfree,hstep,hi⟩ := thin D he.le hB hw hp (by simp : -B+B ≤ (0:K))
  have hsp : Spaced d ε 0 z := by
    cases z with
    | nil => trivial
    | cons x z =>
      rw [Spaced] at hstep ⊢
      exact ⟨hd x,hstep.2⟩
  have hle := hsp.upper (by linarith)
  cases hk : z.length with
  | zero =>
    rw [hk,Nat.cast_zero] at hi
    linarith
  | succ k =>
    refine ⟨z,k,hz,hfree,hsp,hk,?_,?_⟩
    · rw [hk,Nat.cast_succ] at hi
      linarith
    · rw [hk,Nat.cast_succ] at hle
      linarith

end Directed.Witness
