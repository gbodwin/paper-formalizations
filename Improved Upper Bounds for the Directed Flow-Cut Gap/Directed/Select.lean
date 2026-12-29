import Directed.Metric
namespace Directed.Program
open Finset Witness
variable {V K : Type} [DecidableEq V] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d w : V → K} {l : List V} {b u ε B : K}

def select (d w : V → K) (D : Finset V) (B ε : K) : K → K → List V → List V
  | _, _, [] => []
  | u,b,x::l =>
    if 1 ≤ u then []
    else if x ∈ D then select d w D B ε (u+w x) b l
    else if d x < b then select d w D B ε u b l
    else x :: select d w D B ε (u+(B+ε)) (d x + ε) l

theorem select_spec (D : Finset V) (he : 0 ≤ ε) (_hB : 0 ≤ B)
    (hw : ∀ x ∈ l, 0 ≤ w x ∧ w x ≤ B) (hp : Progress d w u l) (hb : b+B ≤ u) :
    let z := select d w D B ε u b l; z.Sublist l ∧ (∀ x ∈ z, x ∉ D) ∧ Spaced d ε b z ∧
      1 ≤ u + (l.map (penalty w D)).sum + (z.length : K) * (B + ε) := by
  dsimp only
  induction l generalizing u b with
  | nil =>
    rw [select]
    refine ⟨List.Sublist.refl _,by simp,by simp [Spaced],?_⟩
    simpa using (show 1 ≤ u from hp)
  | cons x l ih =>
    rw [select]
    by_cases done : 1 ≤ u
    · rw [ite_eq_left done]
      have hnonneg : 0 ≤ ((x::l).map (penalty w D)).sum := by
        apply List.sum_nonneg
        intro t ht
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
        unfold penalty
        split
        · exact (hw y hy).1
        · exact le_rfl
      refine ⟨List.nil_sublist _,by simp,by simp [Spaced],?_⟩
      simpa only [List.length_nil,Nat.cast_zero,zero_mul,add_zero] using
        done.trans (le_add_of_nonneg_right hnonneg)
    rw [ite_eq_right done]
    rw [Progress] at hp
    have hx := hw x List.mem_cons_self
    have ht : ∀ y ∈ l, 0 ≤ w y ∧ w y ≤ B := fun y h => hw _ (List.mem_cons_of_mem _ h)
    by_cases used : x ∈ D
    · rw [ite_eq_left used]
      obtain ⟨hz,hfree,hstep,hi⟩ := ih (u := u + w x) (b := b) ht
        (hp.2.mono (by linarith [hp.1])) (by linarith)
      exact ⟨hz.cons _,hfree,hstep,by simp [penalty,used] at hi ⊢; linarith⟩
    rw [ite_eq_right used]
    by_cases below : d x < b
    · rw [ite_eq_left below]
      obtain ⟨hz,hfree,hstep,hi⟩ := ih ht (hp.2.mono (by linarith : d x + w x ≤ u)) hb
      exact ⟨hz.cons _,hfree,hstep,by simpa [penalty,used] using hi⟩
    rw [ite_eq_right below]
    obtain ⟨hz,hfree,hstep,hi⟩ := ih (u := u + (B+ε)) (b := d x + ε) ht
      (hp.2.mono (by linarith [hp.1])) (by linarith [hp.1])
    refine ⟨hz.cons_cons _,?_,?_,?_⟩
    · simpa only [List.forall_mem_cons] using And.intro used hfree
    · exact ⟨le_of_not_gt below,hp.1.trans (le_of_not_ge done),hstep⟩
    · simp [penalty,used] at hi ⊢
      linarith


omit [DecidableEq V] in
theorem spaced_nodup (he : 0 < ε) (hs : Spaced d ε b l) : l.Nodup := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih =>
    rw [Spaced] at hs
    refine List.nodup_cons.mpr ⟨?_,ih hs.2.2⟩
    intro hx
    obtain ⟨i,hi,ex⟩ := List.getElem_of_mem hx
    have e := (show Spaced d ε b (x::l) from hs).width 0 (i+1) (by simp) (by simp [hi]) (by omega)
    simp [ex] at e
    exact (show 0 < ((i:K)+1)*ε by positivity).not_ge (by linarith)
theorem select_long (D : Finset V) (he : 0 < ε) (hB : 0 ≤ B) (hsmall : B + ε ≤ 1/4)
    (hw : ∀ x ∈ l, 0 ≤ w x ∧ w x ≤ B) (hd : ∀ x, 0 ≤ d x)
    (hp : Progress d w 0 l) (hcost : len (penalty w D) l < 1/4) :
    let z := select d w D B ε 0 (-B) l; ∃ k : ℕ, z.Sublist l ∧ (∀ x ∈ z, x ∉ D) ∧ Spaced d ε 0 z ∧
      z.length = k+1 ∧ 1/2 ≤ (k:K) * (B+ε) ∧ (k:K) * ε ≤ 1 := by
  let z := select d w D B ε 0 (-B) l
  obtain ⟨hz,hfree,hstep,hi⟩ := select_spec D he.le hB hw hp (by simp : -B+B ≤ (0:K))
  change Spaced d ε (-B) z at hstep
  change 1 ≤ 0 + len (penalty w D) l + (z.length:K) * (B+ε) at hi
  have hsp : Spaced d ε 0 z := by
    generalize z = y at hstep ⊢
    cases y with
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
    refine ⟨k,hz,hfree,hsp,hk,?_,?_⟩
    · rw [hk,Nat.cast_succ] at hi
      linarith
    · rw [hk,Nat.cast_succ] at hle
      linarith

end Directed.Program
