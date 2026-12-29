import Amplification
open Finset
open scoped Classical
namespace TokenProof
noncomputable section
variable {X Y U : Type}
def fib [Fintype X] (f : X → Y) (y : Y) := univ.filter fun x => f x = y
@[simp] lemma mem [Fintype X] {f : X → Y} {x : X} {y : Y} : x ∈ fib f y ↔ f x = y := by
  simp [fib]
lemma comp [Fintype X] [Fintype Y] (f : X → Y) (g : Y → U) (u : U) :
    ∑ y ∈ fib g u, (fib f y).card = (fib (g ∘ f) u).card := by
  simpa [fib,Function.comp_def] using sum_card_fiberwise_eq_card_filter univ (fib g u) f

lemma distribute (X Y : Type) [Fintype X] [Fintype Y] (hy : 0 < Fintype.card Y) :
    ∃ f : X → Y, ∀ y,
      (fib f y).card * Fintype.card Y < Fintype.card X + Fintype.card Y ∧
      Fintype.card X < ((fib f y).card + 1)*Fintype.card Y := by
  let n := Fintype.card X
  let m := Fintype.card Y
  let p := Fintype.equivFin X
  let q := Fintype.equivFin Y
  let f (x : X) := q.symm ⟨(p x).val % m,Nat.mod_lt _ hy⟩
  refine ⟨f,fun y => ?_⟩
  let S := fib f y
  have lo : n / m ≤ S.card := by
    let index := Amplification.Partition.index m (n := n)
    rw [← Fintype.card_fin (n/m),← card_univ]
    apply card_le_card_of_injOn (fun i => p.symm (index i (q y)))
    · intro i _
      apply mem.mpr
      apply q.injective
      simp [f,index,Amplification.Partition.index,Nat.add_mod]
      exact Fin.ext (Nat.mod_eq_of_lt (q y).isLt)
    · intro i _ j _ h
      have e : i.val*m+(q y).val = j.val*m+(q y).val :=
        congrArg Fin.val (p.symm.injective h)
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hy (Nat.add_right_cancel e))
  have rem (x : X) (hx : x ∈ S) : (p x).val % m = (q y).val := by
    have e := congrArg q (mem.mp hx)
    simp only [f,Equiv.apply_symm_apply] at e
    exact congrArg Fin.val e
  have bound (b : ℕ) (lt : ∀ x ∈ S, (p x).val / m < b) : S.card ≤ b := by
    rw [← card_range b]
    apply card_le_card_of_injOn (fun x => (p x).val / m) (fun x h => mem_range.mpr (lt x h))
    intro x hx z hz he
    have a := Nat.mod_add_div (p x).val m
    have c := Nat.mod_add_div (p z).val m
    dsimp only at he
    rw [rem x hx,he] at a
    rw [rem z hz] at c
    exact p.injective (Fin.ext (by omega))
  constructor
  · change S.card*m < n+m
    by_cases h : n % m = 0
    · have eq : n/m*m = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
      have c := bound (n/m) fun x _ => (Nat.div_lt_iff_lt_mul hy).mpr
        (eq.symm ▸ (p x).isLt)
      have l := Nat.mul_le_mul_right m c
      change 0 < m at hy
      omega
    · have c := bound (n/m+1) fun x _ =>
        Nat.lt_succ_of_le (Nat.div_le_div_right (p x).isLt.le)
      have l := Nat.mul_le_mul_right m c
      rw [Nat.succ_mul] at l
      have g := Nat.mod_add_div n m
      rw [mul_comm m] at g
      omega
  · change n < (S.card+1)*m
    rw [Nat.succ_mul]
    exact (Nat.lt_div_mul_add hy).trans_le
      (Nat.add_le_add_right (Nat.mul_le_mul_right m lo) m)

theorem split [Fintype X] [Fintype Y] (f : X → U) (g : Y → U)
    (pos : ∀ u, 0 < (fib g u).card) :
    ∃ a : X → Y, g ∘ a = f ∧ ∀ y,
      (fib a y).card * (fib g (g y)).card < (fib f (g y)).card + (fib g (g y)).card ∧
      (fib f (g y)).card < ((fib a y).card+1)*(fib g (g y)).card := by
  choose b hb using fun u => distribute (fib f u) (fib g u) (by simpa only [Fintype.card_coe] using pos u)
  let a (x : X) := (b (f x) ⟨x,mem.mpr rfl⟩).val
  have eq (x : X) : g (a x) = f x := mem.mp (b (f x) ⟨x,mem.mpr rfl⟩).property
  refine ⟨a,funext eq,fun y => ?_⟩
  let v : fib g (g y) := ⟨y,mem.mpr rfl⟩
  have val (u : U) (x : fib f u) : a x.val = (b u x).val := by
    rcases x with ⟨x,hx⟩
    obtain rfl := mem.mp hx
    rfl
  have e : (fib (b (g y)) v).card = (fib a y).card := by
    apply card_bij (fun x _ => x.val)
    · intro x hx
      exact mem.mpr ((val _ x).trans (congrArg Subtype.val (mem.mp hx)))
    · intro x _ z _ he; exact Subtype.ext he
    · intro x hx
      have e := mem.mp hx
      let p : fib f (g y) := ⟨x,mem.mpr ((eq x).symm.trans (congrArg g e))⟩
      exact ⟨p,mem.mpr (Subtype.ext ((val _ p).symm.trans e)),rfl⟩
  simpa only [e,Fintype.card_coe] using hb _ v
end
end TokenProof
