import AlignBill
namespace DynamicSpanners.Align
open Regroup Regroup.Link Restore Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def limit3 (n m K d D x : ℕ) := n+(2*m)/K+draws n x (threshold K d D)*n

def Pass (K d D x : ℕ) (E : ℕ → V × V) (xs : List V) (i : ℕ) :=
  let G := graph E i
  let A := front3 K d D x E xs i
  let R := tail K d D E i
  Sub A G ∧ A.card ≤ limit3 (Fintype.card V) G.card K d D x ∧
  ∀ ⦃u v⦄, Adj G u v → Adj R u v ∨ Within A 3 u v

theorem point3 {K d D T : ℕ} (kp : 0<K) {E : ℕ → V × V} (g : Legal D T E)
    (x i : ℕ) (l : i ≤ T) :
    Reliable V x (Fintype.card V*(Fintype.card V+1)) (fun xs => Pass K d D x E xs i) := by
  classical
  let t := threshold K d D
  let w := (machine K t E i).store
  obtain ⟨ok,eq⟩ := store_ok kp t E i
  have a := (reliable_book (panels K w) x t)
  apply le_trans _ (a.trans (Nat.mul_le_mul_right _ (width K w)))
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro xs m
  refine mem_filter.mpr ⟨(mem_filter.mp m).1,fun hit => (mem_filter.mp m).2 ?_⟩
  dsimp only [Pass,front3,tail]
  split
  · exact ⟨by intro u v e;simp [Adj] at e,by simp,fun _ _ e => .inl e⟩
  next no =>
    have dk : t<K := lt_of_le_of_lt (min_le_left ..) (by omega : d<K)
    have p := paid_ok kp t E i (fun j h => (g j (h.trans l)).1)
    have size := (bound kp ok (seed x xs t)).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (sample_size _ _)) _)
    rw [←eq] at p
    rw [reply_eq kp,←eq]
    exact ⟨side (fitted ok kp).1 _,size,three dk ok p hit⟩

/-- The selected times can be arbitrarily late. No union bound over earlier history. -/
theorem observed {p : ℕ} {I : Finset ℕ} (n2 : 2 ≤ Fintype.card V)
    (l : I.card ≤ 4*(Fintype.card V)^2) (Q : ℕ → List V → Prop)
    (a : ∀ i, Reliable V (rounds p (Fintype.card V)) (Fintype.card V*(Fintype.card V+1)) (Q i)) :
    let n := Fintype.card V
    let U := tapes V (rounds p n*(n+1))
    n^p*(bad U fun xs => ∀ i∈I, Q i xs).card ≤ U.card := by
  intro n U
  let x := rounds p n
  have b := reliable_all I Q a
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^x from Nat.pow_pos (by decide))
  rw [←Nat.mul_assoc,Nat.mul_comm (2^x),Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ b).trans (by
    rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (calibrate n2 l))

theorem lemma41 {K d D T : ℕ} (kp : 0<K) {E : ℕ → V × V} (g : Legal D T E)
    (p : ℕ) (n2 : 2 ≤ Fintype.card V) (l : T ≤ 4*(Fintype.card V)^2) :
    let n := Fintype.card V
    let x := rounds p n
    let U := tapes V (x*(n+1))
    (∀ (xs : List V) (i : ℕ), i<T →
      Single (tail K d D E (i+1)) ∧ Sub (tail K d D E (i+1)) (graph E (i+1)) ∧
      Degree (tail K d D E (i+1)) (D*d/K) ∧ edits (tail K d D E i) (tail K d D E (i+1)) ≤ 3 ∧
      work3 K d D x E xs i ≤ 654*K) ∧
    n^p*(bad U fun xs => ∀ i<T, Pass K d D x E xs (i+1)).card ≤ U.card := by
  intro n x U
  refine ⟨step kp g x,?_⟩
  let Q := fun i xs => i<T → Pass K d D x E xs (i+1)
  have a (i : ℕ) : Reliable V x (n*(n+1)) (Q i) := by
    by_cases lt : i<T
    · exact (point3 (d:=d) kp g x (i+1) lt).weaken (fun _ h _ => h)
    · simp [Reliable,Q,lt,bad]
  simpa only [mem_range,show (∀ xs, (∀ i<T, Q i xs) ↔
    (∀ i<T, Pass K d D x E xs (i+1))) from fun _ => ⟨fun a i l => a i l l,fun a i _ l => a i l⟩]
    using observed (I:=range T) n2 (by simpa) Q a

end DynamicSpanners.Align
