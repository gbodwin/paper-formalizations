import EventBudget
namespace DynamicSpanners.Events
open Finset Plan
variable {V : Type*} [LinearOrder V] [Fintype V]

def outputAt (a : ℕ) (E : ℕ → Edge V) (xs : List V) (i : ℕ) :=
  let n := Fintype.card V
  let S := seed (samples a n) xs
  let p := setup a n
  read S p (live S p E i).idx

def succeeds (a : ℕ) (E : ℕ → Edge V) (xs : List V) (i : ℕ) :=
  Spanner 3 (history E i) (outputAt a E xs i) ∧ (outputAt a E xs i).card ≤ size a (Fintype.card V)

theorem point {a : ℕ} (large : 16*(a+7) ≤ (Fintype.card V).log2)
    (E : ℕ → Edge V) (i : ℕ) :
    let n := Fintype.card V
    Reliable V (samples a n) ((setup a n).views*n) (fun xs => succeeds a E xs i) := by
  obtain ⟨fit,bd,w,_,_,sizeBound⟩ := settings large
  obtain ⟨v,eq⟩ := run_ok (drive_ok fit bd w) E i
  apply (reliable_plan v _).weaken
  intro xs hits
  obtain ⟨sub,cov,cap⟩ := correctness .three .three le_rfl v hits
  rw [eq] at sub cov
  unfold succeeds outputAt
  simp only [live_ok,alone,read_ok]
  exact ⟨adjacency sub cov,cap.trans ((budget_mono .three .three _ _
    (fun _ => sample_size _ xs)).trans sizeBound)⟩

def steady (a : ℕ) (E : ℕ → Edge V) (xs : List V) (i : ℕ) : Prop :=
  let n := Fintype.card V
  let S := seed (samples a n) xs
  let p := setup a n
  let y := live S p E i
  let z := send S p y (absent p y.main (E i)) (E i)
  p.input y.main = history E i ∧ p.Valid y.main ∧ p.Local (width a n) y.main ∧
  y.idx = mirror S p y.main ∧ z.calls ≤ limit n ∧ bill (width a n) z ≤ budget a n

theorem deterministic {a : ℕ} (large : 16*(a+7) ≤ (Fintype.card V).log2)
    (E : ℕ → Edge V) (xs : List V) (i : ℕ) : steady a E xs i := by
  let n := Fintype.card V
  let W := width a n
  obtain ⟨fit,bd,w,f,_,_⟩ := settings large
  have step := drive_ok (V:=V) fit bd w
  obtain ⟨v,eq⟩ := run_ok step E i
  obtain ⟨_,_,calls,cost⟩ := tick_ok step _ v (E i)
  let z := tick (setup a n) (run (setup a n) E i) (E i)
  have k : z.calls ≤ limit n := calls.trans f
  have c : z.work ≤ unit W*z.calls := cost
  unfold steady
  simp only [live_ok,send_ok]
  refine ⟨eq,v,local_of_valid bd v (fun _ => card_le_univ _),rfl,k,?_⟩
  change W+1+z.work+(W+16)*z.calls ≤ W+1+price W*limit n
  have bound := Nat.mul_le_mul_left (price W) k
  rw [show price W * z.calls = unit W*z.calls + (W+16)*z.calls by unfold price; ring] at bound
  omega

/-- Observation indices can be arbitrarily late. Only their number is bounded.
The event uses the same tape at every queried time. -/
theorem theorem42 {a : ℕ} (large : 16*(a+7) ≤ (Fintype.card V).log2)
    (E : ℕ → Edge V) :
    let n := Fintype.card V
    let T := tapes V (samples a n*(n+1))
    T.card = n^(samples a n*(n+1)) ∧
    (∀ xs i, steady a E xs i) ∧
    size a n ^ 2 ≤ 64*(3*height n+4)^2*n^3*samples a n ∧
    (budget a n * logWidth n)^4 ≤ 896^4 * 16^5 * (a+7)^2 * n^3 * logWidth n ^ 14 ∧
    ∀ I : Finset ℕ, I.card ≤ 4*n^2 →
      n^a * (bad T (fun xs => ∀ i ∈ I, succeeds a E xs i)).card ≤ T.card := by
  intro n T
  refine ⟨tapes_size _,deterministic large E,(limits large).1,(limits large).2,?_⟩
  intro I len
  have acc := (arithmetic large len).2.2.2.2.2.2.2.2
  have views := (settings large).2.2.2.2.1
  have power : n^a*(I.card*((setup a n).views*n)) ≤ 2^samples a n :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n views))).trans acc
  have h := reliable_all I (fun i xs => succeeds a E xs i) fun i => point large E i
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^samples a n from Nat.pow_pos (by decide))
  rw [← Nat.mul_assoc, Nat.mul_comm (2^samples a n),Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ h).trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ power)
end DynamicSpanners.Events
