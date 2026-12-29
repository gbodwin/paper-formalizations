import GraphRegularity.Second
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Second
open Clique
variable {V : Type} [Fintype V]

def D (X : Mat V) := ∑ p, |X p|
def c (A : Mat V) := 2*D (double A)+1
def Y (A : Mat V) : Mat (Bool × V) := fun p => c A + double A p

theorem mass_double (A : Mat V) : D (double A) = 2 * D A := by
  unfold D
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,double,ite_true,Bool.false_eq_true,
    ite_false,abs_zero,abs_neg,sum_const_zero,zero_add,add_zero,two_mul]

theorem scale (A : Mat V) : 0 < c A / 4 ∧ ∀ p, |double A p| ≤ c A / 4 := by
  have hn : 0 ≤ D A := sum_nonneg fun _ _ => abs_nonneg _
  have hi (p) : |A p| ≤ D A :=
    single_le_sum (f := fun q => |A q|) (fun _ _ => abs_nonneg _) (mem_univ p)
  rw [c,mass_double]
  refine ⟨by positivity,fun p => ?_⟩
  have e := hi (p.1.2,p.2.2)
  unfold double
  split_ifs <;> (try simp only [abs_zero,abs_neg]) <;> linarith

theorem positive (A : Mat V) (p) : 0 < Y A p := by
  have h := scale A
  unfold Y
  linarith only [h.1,(abs_le.mp (h.2 p)).1]

theorem shifted_eq (A : Mat V) : Y A = shifted (double A) (c A/4) := by
  funext p; unfold shifted Y; ring

theorem whole_first (A : Mat V) {C : Cut (Bool × V)}
    (h : Maximizes (input (Y A) (ones _)) C) : C = whole _ := by
  have m := scale A
  have e : atom (ones _) C = atom (ones _) (whole _) := by
    refine full_of_max (Y A) m.1 (fun p => ?_) ?_ _ (h _)
    · unfold Y
      constructor <;> linarith only [(abs_le.mp (m.2 p)).1,(abs_le.mp (m.2 p)).2]
    · rw [total]
      simp only [Y,sum_add_distrib,sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,
        show (∑ p, double A p) = 0 from double_zero A,Nat.cast_mul]
      ring
  have eq (i : Bool × V) := congrArg (fun w : Vec ((Bool × V) × _) => w (i,i)) e
  apply Prod.ext <;> funext i <;> specialize eq i <;>
    cases a : C.1 i <;> cases b : C.2 i <;> simp [atom,ones,inside,whole,a,b,root] at eq ⊢

theorem first (A : Mat V) : residualAt (Y A) 1 = input (double A) (ones _) := by
  rw [shifted_eq]
  exact first_residual _ (scale A).1 (scale A).2 (double_zero A)

theorem recover (A : Mat V) (C : Cut (Bool × V)) (hc : Maximizes (residualAt (Y A) 1) C) :
    ∀ S T, val A S T ≤ val A (left C (extract A C)) (right C (extract A C)) := by
  rw [first] at hc
  intro S T
  rw [← lifted]
  exact (hc _).trans (double_le A C)

theorem second_required {A : Mat V} (ha : A ≠ 0) : residualAt (Y A) 1 ≠ 0 := by
  rw [first]
  intro h
  apply ha
  funext p
  have g := congrArg (fun w : Vec ((Bool × V) × _) => w ((true,p.1),(true,p.2))) h
  simpa [input,ones,root,double] using g

theorem two_steps (e : Rel V) (v : V) (C : Cut (Bool × V))
    (hc : Maximizes (residualAt (Y (hard e)) 1) C) :
    let b := extract (hard e) C
    left C b = right C b ∧ complete e (left C b) ∧
      ∀ U, complete e U → U.card ≤ (left C b).card :=
  reduction e v _ _ (recover _ _ hc)

theorem symmetric (e : Rel V) (hs : ∀ i j, e i j = e j i) (p : (Bool × V) × Bool × V) :
    Y (hard e) p.swap = Y (hard e) p := by
  rcases p with ⟨⟨a,i⟩,b,j⟩
  have h : hard e (j,i) = hard e (i,j) := hard_symm e hs (i,j)
  cases a <;> cases b <;> simp [Y,double,h]

end GraphRegularity.Second
