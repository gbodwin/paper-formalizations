import Padding

noncomputable section
set_option autoImplicit false
namespace BBW
open Cycles Pad

def SymmetricGraph {V : Type} (E : V → V → Prop) (w : Weight V) :=
  (∀ x y, E x y → E y x) ∧ (∀ x y, w x y = w y x)

def Lower (n : ℕ) (β α b : ℝ) (dag und : Bool) : Prop :=
  ∃ (W : Type) (f : Fintype W) (F : W → W → Prop) (g : Weight W),
    @Fintype.card W f = n ∧ (dag = true → Acyclic F) ∧
    (und = true → SymmetricGraph F g) ∧ Forces F g β α b

theorem fill {n : ℕ} {V : Type} [Fintype V] {E : V → V → Prop} {g : Weight V}
    {β α b : ℝ} {dag und : Bool} (le : Fintype.card V ≤ n)
    (acyc : dag = true → Acyclic E) (sym : und = true → SymmetricGraph E g)
    (force : Forces E g β α b) : Lower n β α b dag und := by
  let m := n - Fintype.card V
  refine ⟨Plus V m,inferInstance,Arc E,up g,?_,fun a => acyclic (acyc a),?_,extend force⟩
  · simp only [Plus,Fintype.card_sum,Fintype.card_fin,m]; omega
  · intro u
    obtain ⟨rel,w⟩ := sym u
    constructor
    · intro a b e
      cases a <;> cases b <;> try exact False.elim e
      exact rel _ _ e
    · intro a b
      cases a <;> cases b <;> try rfl
      exact w _ _

theorem exact_model {V : Type} (E : V → V → Prop) (g h : Weight V) :
    TwoSided E g h 1 1 ↔ Preserves E g h := by
  simp only [TwoSided,Preserves,approx_one]

theorem stretch_model {V : Type} (E : V → V → Prop) (g h : Weight V) (a : ℝ) :
    TwoSided E g h 1 a ↔ OneSided E g h a := by
  simp only [TwoSided,OneSided,approx_one]

theorem all17 (n : ℕ) (hn : 12 ≤ n) (a : ℝ) : Lower n 1 a (2^(n/6)) false false := by
  obtain ⟨card,pos,force⟩ := Directed.theorem17 (n/3-1) (le_max_left 1 a)
  apply fill (V := Node (n/3-1) 3) (E := Directed.D) (g := Directed.g (max 1 a))
    (by omega) (by simp) (by simp)
  refine ⟨pos,?_⟩
  intro h hp pres
  have narrow := (stretch_model _ _ _ _).mp pres
  have relaxed : OneSided Directed.D (Directed.g (max 1 a)) h (max 1 a) := by
    intro u v p sh q
    exact (narrow p sh q).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (q.val.nonneg pos))
  obtain ⟨r,ar,bd⟩ := force h hp relaxed
  exact ⟨r,ar,(pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : n/6 ≤ n/3-1)).trans bd⟩

theorem all14 (n : ℕ) (hn : 12 ≤ n) : Lower n 1 1 (2^(n/6)) false false :=
  all17 n hn 1

theorem all18 (n : ℕ) (hn : 20 ≤ n) (ε : ℝ) (he : ε ≤ 1/12) :
    Lower n 1 (1+ε) (2^(n/10)) false true := by
  obtain ⟨card,rel,w,pos,force⟩ := Undirected.theorem18 (n/5-1) ε he
  apply fill (V := Node (n/5-1) 5) (E := Undirected.U) (g := Undirected.g true)
    (by omega) (by simp) (fun _ => ⟨rel,w⟩)
  refine ⟨pos,?_⟩
  intro h hp pres
  obtain ⟨r,ar,bd⟩ := force h hp ((stretch_model _ _ _ _).mp pres)
  exact ⟨r,ar,(pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : n/10 ≤ n/5-1)).trans bd⟩

theorem all15 (n : ℕ) (hn : 20 ≤ n) : Lower n 1 1 (2^(n/10)) false true := by
  simpa using all18 n hn 0 (by norm_num)

theorem all110 {α β : ℝ} (hb : 1 < β) (ha : 1 < α) :
    ∃ T : ℕ, ∀ n : ℕ, T ≤ n → Lower n β α (β^(n.sqrt/3)) true false := by
  obtain ⟨T,hT⟩ := Grid.theorem110 hb ha
  refine ⟨(T+1)^2,?_⟩
  intro n hn
  have h : T+1 ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  obtain ⟨card,dag,pos,c,force⟩ := hT (n.sqrt-1) (by omega)
  apply fill (V := Grid.V (n.sqrt-1)) (E := Grid.E) (g := Grid.g α)
    (by rw [card,Nat.sub_add_cancel (by omega : 1 ≤ n.sqrt)]; exact Nat.sqrt_le' n)
    (fun _ => dag) (by simp)
  refine ⟨pos,?_⟩
  intro w hp pres
  obtain ⟨r,ar,bd⟩ := force w hp pres
  exact ⟨r,ar,(pow_le_pow_right₀ hb.le (by omega : n.sqrt/3 ≤ (n.sqrt-1)/2)).trans bd⟩

end BBW
