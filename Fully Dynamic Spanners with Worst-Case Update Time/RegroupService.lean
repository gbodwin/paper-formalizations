import RegroupDelta
import RegroupSampling
namespace DynamicSpanners.Regroup
open Finset Buffered
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- A master dispatches individual block membership changes. E i includes the
changed neighbor, including moves during hole filling. Jobs are serial within
a server, so suspended scans resume on that server's own copy. -/
def charge (k K : ℕ) (e : V × V) (xs : List V) :=
  1 + if marked k e xs then K else 0

omit [Fintype V] in
theorem charged {X : Finset V} {K : ℕ} (x u : V) (xs : List V) (k : ℕ)
    (cap : (insert x X).card ≤ K) :
    let S := sample k xs
    let work := if x ∈ S then insert x X else {x}
    work.card ≤ charge k K (u,x) xs ∧ ∀ v ∉ work,
      (v ∈ X ↔ v ∈ insert x X) ∧ (v ∈ X → lamp S X = lamp S (insert x X)) := by
  obtain ⟨a,b⟩ := inspect X (sample k xs) x K cap
  refine ⟨a.trans ?_,b⟩
  unfold charge
  by_cases h : x ∈ sample k xs
  · simp [h,show marked k (u,x) xs from Or.inr h]
  · simp [h]

variable (E : ℕ → V × V) (k K B P : ℕ) (xs : List V)

def pending : ℕ → ℕ
  | 0 => 0
  | i+1 => pending i + charge k K (E i) xs - (1+P)

theorem scaleDebt (t : ℕ) (fit : K*B ≤ Fintype.card V*P) :
    Fintype.card V * pending E k K P xs t ≤ K * debt E k B xs t := by
  let n := Fintype.card V
  induction t with
  | zero => simp [pending,debt]
  | succ t ih =>
    have eq : n*charge k K (E t) xs = n+K*spike k (E t) xs := by
      unfold charge spike
      split <;> unfold n <;> ring
    change n*_ ≤ _
    rw [pending,debt,Nat.mul_sub,Nat.mul_sub,Nat.mul_add,eq,Nat.mul_add n,
      Nat.mul_one,Nat.mul_add K]
    unfold n at *
    omega

/-- Abstract dictionary operations. Each task is a state endomorphism.
This checks arbitrary paused prefixes, with a per-atom work envelope. -/
def through {A : Type*} (jobs : ℕ → List A) : ℕ → List A
  | 0 => []
  | t+1 => through jobs t ++ jobs t

def queue {A : Type*} (jobs : ℕ → List A) (P : ℕ) : ℕ → List A
  | 0 => []
  | t+1 => (queue jobs P t ++ jobs t).drop (1+P)

def serve {A : Type*} (jobs : ℕ → List A) (P t : ℕ) :=
  (queue jobs P t ++ jobs t).take (1+P)

theorem sequential {A : Type*} (jobs : ℕ → List A) (P t : ℕ) :
    through (serve jobs P) t ++ queue jobs P t = through jobs t ∧
    (serve jobs P t).length ≤ 1+P := by
  refine ⟨?_,by rw [serve,List.length_take]; exact min_le_left ..⟩
  induction t with
  | zero => rfl
  | succ i ih =>
    rw [through,through,serve,queue,List.append_assoc,List.take_append_drop,←List.append_assoc,ih]

theorem finished {A : Type*} (jobs : ℕ → List A) (t : ℕ)
    (limit : ∀ i < t, (jobs i).length ≤ charge k K (E i) xs)
    (fit : K*B ≤ Fintype.card V*P) (yes : debt E k B xs t = 0) :
    through (serve jobs P) t = through jobs t := by
  have bound (i : ℕ) (l : i ≤ t) : (queue jobs P i).length ≤ pending E k K P xs i := by
    induction i with
    | zero => simp [queue,pending]
    | succ i ih =>
      rw [queue,List.length_drop,List.length_append,pending]
      exact Nat.sub_le_sub_right (Nat.add_le_add (ih (by omega)) (limit i l)) _
  have z := scaleDebt E k K B P xs t fit
  rw [yes,Nat.mul_zero] at z
  have vp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨(E 0).1⟩
  have done := (bound t le_rfl).trans (Nat.le_of_mul_le_mul_left
    (z.trans (Nat.mul_zero (Fintype.card V)).ge) vp)
  have q : queue jobs P t = [] := List.length_eq_zero_iff.mp (by omega)
  simpa [q] using (sequential jobs P t).1

def reserve (b M h : ℕ) := 16*b*M*h

theorem service44 {n q h b : ℕ} (lo : q^9 ≤ 512*n) (room : 8192*b ≤ q^2) :
    q^3*(q^3*h^2)*reserve b (q^6) h ≤ n*(q^5*h^3) := by
  unfold reserve
  calc
    _ = q^9*(8192*b)*q^3*h^3 / 512 := by
      rw [show q^9*(8192*b)*q^3*h^3 = q^3*(q^3*h^2)*(16*b*q^6*h)*512 by ring,
        Nat.mul_div_cancel _ (by decide)]
    _ ≤ 512*n*q^2*q^3*h^3 / 512 := Nat.div_le_div_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul lo room)))
    _ = _ := by rw [show 512*n*q^2*q^3*h^3 = n*(q^5*h^3)*512 by ring,
      Nat.mul_div_cancel _ (by decide)]

theorem service45 {n q h b : ℕ} (lo : q^4 ≤ 16*n) (room : 256*b*h ≤ q) :
    (q*h)*(q*h*h^2)*reserve b (q^3) h ≤ n*(q^2*h^4) := by
  have step : reserve b (q^3) h ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16 by decide)
    exact (show 16*reserve b (q^3) h = 256*b*h*q^3 by unfold reserve; ring).le.trans
      ((Nat.mul_le_mul_right _ room).trans ((show q*q^3=q^4 by ring).le.trans lo))
  exact (Nat.mul_le_mul_left _ step).trans (le_of_eq (by ring))
end DynamicSpanners.Regroup
