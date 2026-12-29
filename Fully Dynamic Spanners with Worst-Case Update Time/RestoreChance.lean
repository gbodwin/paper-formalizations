import RestoreBill
namespace DynamicSpanners.Restore
open Regroup Regroup.Link Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def Budget (n m K d D x : ℕ) := n+(2*m)/K+(draws n x (threshold K d D))^2

def Correct (K d D x : ℕ) (E : ℕ → V × V) (xs : List V) (i : ℕ) :=
  let G := graph E i
  let A := front K d D x E xs i
  let R := tail K d D E i
  Sub A G ∧ A.card ≤ Budget (Fintype.card V) G.card K d D x ∧
  ∀ ⦃u v⦄, Adj G u v → Adj R u v ∨ Within A 5 u v

theorem point {K d D T : ℕ} (kp : 0<K) {E : ℕ → V × V} (g : Legal D T E)
    (x i : ℕ) (l : i ≤ T) :
    Reliable V x (Fintype.card V*(Fintype.card V+1)) (fun xs => Correct K d D x E xs i) := by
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
  dsimp only [Correct,front,tail]
  split
  · exact ⟨by intro u v e;simp [Adj] at e,by simp,fun _ _ e => .inl e⟩
  next no =>
    have dk : t<K := lt_of_le_of_lt (min_le_left ..) (by omega : d<K)
    have p := paid_ok kp t E i (fun j h => (g j (h.trans l)).1)
    have size := (small kp ok (seed x xs t)).trans (Nat.add_le_add_left
      (Nat.pow_le_pow_left (sample_size _ _) 2) _)
    rw [←eq] at p
    rw [answer_eq kp,←eq]
    exact ⟨(contained (fitted ok kp).1 _ t).1,size,five dk ok p hit⟩

def rounds (p n : ℕ) := (p+7)*Plan.logWidth n

theorem calibrate {n p T : ℕ} (n2 : 2≤n) (l : T ≤ 4*n^2) :
    n^p * (T*(n*(n+1))) ≤ 2^rounds p n := by
  have a := Nat.pow_le_pow_left n2 3
  calc
    _ ≤ n^p * ((4*n^2)*(n*(2*n))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul l (Nat.mul_le_mul_left _ (by omega)))
    _ = 8 * n^(p+4) := by rw [Nat.pow_add];ring
    _ ≤ n^3 * n^(p+4) := Nat.mul_le_mul_right _ a
    _ = n^(p+7) := by rw [←Nat.pow_add,show 3+(p+4)=p+7 by omega]
    _ ≤ 2^rounds p n := by
      rw [rounds,Nat.mul_comm,Nat.pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_log2_self.le _

theorem simultaneous {K d D T : ℕ} (kp : 0<K) {E : ℕ → V × V} (g : Legal D T E)
    (p : ℕ) (n2 : 2 ≤ Fintype.card V) (l : T ≤ 4*(Fintype.card V)^2) :
    let n := Fintype.card V
    let x := rounds p n
    let U := tapes V (x*(n+1))
    n^p*(bad U fun xs => ∀ i<T, Correct K d D x E xs (i+1)).card ≤ U.card := by
  intro n x U
  let Q := fun i xs => i<T → Correct K d D x E xs (i+1)
  have a (i : ℕ) : Reliable V x (n*(n+1)) (Q i) := by
    by_cases lt : i<T
    · exact (point (d:=d) kp g x (i+1) lt).weaken (fun _ h _ => h)
    · simp [Reliable,Q,lt,bad]
  have b := (reliable_all (range T) Q a).weaken
    (Q:=fun xs => ∀ i<T, Correct K d D x E xs (i+1))
    (fun _ h i m => h i (mem_range.mpr m) m)
  rw [card_range] at b
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^x from Nat.pow_pos (by decide))
  rw [←Nat.mul_assoc,Nat.mul_comm (2^x),Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ b).trans (by
    rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (calibrate n2 l))
end DynamicSpanners.Restore
