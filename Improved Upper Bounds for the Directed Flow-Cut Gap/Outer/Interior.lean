import Outer.Main
namespace Directed.Outer
open Finset Source Adaptive Witness
variable {V : Type} [LinearOrder V] {G : V → V → Prop} {U : Finset V} {a b : V}
  {P : Finset (Pair V)} {w y : Weights V} {B A L ρ : ℝ}

theorem restore : Can G U a b ↔ Rel G (insert a (insert b U)) a b := by
  constructor
  · intro p
    exact ⟨by simp,by simp,p.mono (by intro x hx; simp [hx])⟩
  intro r
  apply r.2.2.trim.mono
  intro i hi
  simp only [mem_erase,mem_insert] at hi
  exact hi.2.2.resolve_left hi.2.1 |>.resolve_left hi.1

theorem selected_endpoint (p : Can G U a b) (h : a ∉ U ∨ b ∉ U) :
    Rel G (insert a (insert b U)) a b ∧ ¬ Rel G U a b :=
  ⟨restore.mp p,fun r => h.elim (fun t => t r.1) (fun t => t r.2.1)⟩

theorem interior {k : ℕ} {q : Tile V k} {d : V → ℝ} {ε : ℝ}
    (o : Origin G U a b d ε q) :
    Rel G (insert a (insert b U)) a b ∧ q.used ⊆ U ∧ a ∉ q.used ∧ b ∉ q.used := by
  obtain ⟨l,z,s,u,t,_,_,_,e,_⟩ := o
  rw [e]
  have h : z.toFinset ⊆ l.toFinset := fun _ h => List.mem_toFinset.mpr (t.subset (List.mem_toFinset.mp h))
  exact ⟨restore.mp (s.1.can u), fun i hi => u i (List.mem_toFinset.mp (h hi)),
    fun hi => s.2.2.1 (List.mem_toFinset.mp (h hi)),
    fun hi => s.2.2.2.1 (List.mem_toFinset.mp (h hi))⟩

variable [Fintype V] [DecidableRel G]
theorem nonempty_paths (v : OK G P U w B) (hb : 0 ≤ B) (ha : 1 ≤ A)
    (hl : 32*A ≤ L) (cap : B ≤ A/L) (m : Min G P U B y)
    (stay : W P U w ≤ ρ * W P U y) (hr : 0 ≤ ρ) (pos : 0 < W P U w) :
    ∃ (k : ℕ) (T : ↥P → Finset (Tile V k)), 0<k ∧
      L ≤ 32*A*(4*(k:ℝ)-1) ∧ 4*(k:ℝ)-1 ≤ L ∧
      (∀ j : ↥P, Records G U j.val.1 j.val.2 (dist G w j.val) (1/L) (T j)) ∧
      W P U w ≤ 8*ρ*A*Fintype.card (Σ j, ↥(T j)) ∧
      Nonempty (Σ j, ↥(T j)) ∧
      ∀ j : ↥P, ∀ q ∈ T j,
        Rel G (insert j.val.1 (insert j.val.2 U)) j.val.1 j.val.2 ∧
        q.used ⊆ U ∧ j.val.1 ∉ q.used ∧ j.val.2 ∉ q.used := by
  obtain ⟨k,T,h,u,l,r,b⟩ := lemma18 v hb ha hl cap m stay hr
  refine ⟨k,T,h,u,l,r,b,?_,fun j q e => interior ((r j).2 q e)⟩
  apply Fintype.card_pos_iff.mp
  by_contra! e
  rw [Nat.eq_zero_of_le_zero e,Nat.cast_zero,mul_zero] at b
  exact pos.not_ge b

theorem all_mass (v : OK G P U w B) (hb : 0 ≤ B) (ha : 1 ≤ A)
    (hl : 32*A ≤ L) (hi : L ≤ Fintype.card V) (big : (Fintype.card V:ℝ) ≤ L^3)
    (cap : B ≤ A/L) (m : Min G P U B y)
    (stay : W P U w ≤ ρ * W P U y) (hr : 0 ≤ ρ) :
    let n := Fintype.card V
    (U = ∅ ∧ W P U w = 0 ∧ ¬∃ a b, Rel G U a b) ∨
    ∃ a b, Rel G U a b ∧ (W P U w)^2*L^3 ≤
      (n:ℝ)^3*(multiplier n A ρ*Q P (dist G w) (a,b))^2 := by
  intro n
  rcases (W_nn v).eq_or_lt with e|p
  · rcases U.eq_empty_or_nonempty with z|u
    · exact .inl ⟨z,e.symm,by simp [z,Rel]⟩
    exact .inr (zero17 e.symm u n _)
  exact .inr (lemma17 v hb ha hl hi big cap m stay hr p)
end Directed.Outer
