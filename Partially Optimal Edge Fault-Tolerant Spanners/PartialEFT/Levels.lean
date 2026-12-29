import PartialEFT.Rooted

namespace PartialEFT.Incidence
open Finset
variable {L R E : Type} [Fintype L] [Fintype R] [Fintype E]
  [DecidableEq L] [DecidableEq R] {q i : ℕ}

def level (a : L → ℕ) (i : ℕ) := (univ.filter fun x => a x = i).card

def Regular (f : E → L) (n : ℕ) := ∀ x, (univ.filter (fun e => f e = x)).card = n

omit [Fintype L] in
theorem Regular.edges {f : E → L} {n : ℕ} (h : Regular f n) (T : Finset L) :
    (univ.filter fun e => f e ∈ T).card = T.card*n := by
  rw [← sum_card_fiberwise_eq_card_filter]
  simp [h _]

def Parent (f : E → L) (a : L → ℕ) (b : E → ℕ) (i : ℕ) :=
  ∀ x, a x = i → ∃! e, f e = x ∧ b e + 1 = i

omit [Fintype R] [DecidableEq R] in
theorem down {f : E → L} {a : L → ℕ} {b : E → ℕ} (h : Parent f a b i) :
    (univ.filter (fun e => a (f e) = i ∧ b e + 1 = i)).card = level a i := by
  let T := univ.filter (fun x => a x = i)
  let U := univ.filter (fun e => b e + 1 = i)
  have eq : (univ.filter (fun e => a (f e) = i ∧ b e + 1 = i)) =
      U.filter (fun e => f e ∈ T) := by
    ext
    simp [U,T,and_comm]
  rw [eq,← sum_card_fiberwise_eq_card_filter]
  calc
    _ = ∑ _x ∈ T, 1 := by
      refine sum_congr rfl fun x hx => card_eq_one.mpr ?_
      obtain ⟨e,he,v⟩ := h x (mem_filter.mp hx).2
      refine ⟨e,?_⟩
      ext d
      simp only [U,mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun hd => v d hd.symm,fun eq => eq.symm ▸ he.symm⟩
    _ = _ := by simp [T,level]

theorem next_level {f : E → L} {g : E → R} {a : L → ℕ} {b : R → ℕ} {n : ℕ}
    (deg : Regular f (n+1))
    (step : ∀ e, a (f e) + 1 = b (g e) ∨ b (g e) + 1 = a (f e))
    (front : Parent g b (a ∘ f) (i+1))
    (back : 0 < i → Parent f a (b ∘ g) i) :
    level b (i+1) = level a i * (if i = 0 then n+1 else n) := by
  let T := univ.filter (fun x => a x = i)
  let U := univ.filter (fun e => f e ∈ T)
  have all : U.card = level a i*(n+1) := deg.edges T
  have split := card_filter_add_card_filter_not (s := U) (fun e => b (g e) + 1 = i)
  have up : (U.filter (fun e => ¬b (g e) + 1 = i)).card = level b (i+1) := by
    rw [← down front]
    congr 1
    ext e
    simp only [U,T,mem_filter,mem_univ,true_and,Function.comp_apply]
    have := step e
    omega
  rw [up,all] at split
  split
  · subst i
    simpa using split
  · rename_i ne
    have d : (U.filter (fun e => b (g e) + 1 = i)).card = level a i := by
      rw [← down (back (by omega))]
      congr 1
      ext e
      simp [U,T]
    rw [d,mul_add,mul_one] at split
    omega

variable {I : Incidence L R E} {o : L}

theorem Layers.lines (D : I.Layers o) (pt : Regular I.point (q+1))
    (ln : Regular I.line (q^2+1)) :
    Fintype.card R = (q+1)*(1+q^3+q^6+q^9) := by
  have p : ∀ i, 0 < i → i < 8 → Parent I.point D.p (D.r ∘ I.line) i := by
    rintro i pos lt x rfl
    exact D.parentP x pos lt
  have r : ∀ i, Parent I.line D.r (D.p ∘ I.point) i := by
    rintro i y rfl
    exact D.parentR y
  have z : level D.p 0 = 1 := by
    unfold level
    exact card_eq_one.mpr ⟨o,by ext x; simp [D.root]⟩
  have a := next_level pt D.step (r 1) (by omega)
  have b := next_level ln (fun e => (D.step e).symm) (p 2 (by decide) (by decide)) (fun _ => r 1)
  have c := next_level pt D.step (r 3) (fun h => p 2 h (by decide))
  have d := next_level ln (fun e => (D.step e).symm) (p 4 (by decide) (by decide)) (fun _ => r 3)
  have e := next_level pt D.step (r 5) (fun h => p 4 h (by decide))
  have g := next_level ln (fun e => (D.step e).symm) (p 6 (by decide) (by decide)) (fun _ => r 5)
  have k := next_level pt D.step (r 7) (fun h => p 6 h (by decide))
  have total : Fintype.card R = level D.r 1 + level D.r 3 + level D.r 5 + level D.r 7 := by
    unfold level
    simp only [card_filter,← sum_add_distrib]
    rw [show Fintype.card R = ∑ _ : R, (1:ℕ) from by simp]
    apply sum_congr rfl
    intro y _
    have := D.odd y
    have := D.lineBound y
    split_ifs <;> omega
  simp only [Nat.reduceAdd, Nat.reduceEqDiff, ite_true,ite_false] at a b c d e g k
  rw [total,k,g,e,d,c,b,a,z]
  ring
end PartialEFT.Incidence
