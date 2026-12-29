import InputQueues
namespace ShortcutRAM.Fast
open GreedyShortcuts Pre Cache E Cmd Queue ShortcutRAM.Dense
variable {seedMem : Mem} {c : Config} {m t u : Mem} {d i j k a l b : ℕ} {xs ys : List Pair} {x : Pair}

variable {q : ShortcutRAM.Dense.Layout} {S : Schedule} {G : Edges}
theorem clip (hq : q.OK) (law : Law S (fun x => x.1+x.2 ≤ k) G (0,0)) (r' f : ℕ)
    (hr : r' ≤ 64) (ne : r'≠q.tail) {bound : E} (he : bound.eval c m = k)
    (hk : k ≤ f*(c.n+1)) (lim : k ≤ 2*c.n) (more : k ≤ l) (body : E → Cmd)
    (P : Mem → Prop) (init : P m) (reset : ∀ t, P t → ∀ j, P (setReg c t r' j))
    (p : ShortcutRAM.Dense.Tape q m 0 (S.keep (0,k))) (enough : S.charge (0,k) ≤ k)
    (w : Pair → ℕ)
    (step : ∀ i t x ys, P t → register t r'=i → ShortcutRAM.Dense.Tape q t i (x::ys) →
      i+(x::ys).length ≤ 2*c.n → x.1+x.2 ≤ k → S.active x = true →
      let z := act c (body (r r')) t
      P z ∧ ShortcutRAM.Dense.Tape q z (i+1) (ys ++ (S.children x).filter S.active) ∧ Ink seedMem c d t z (S.localEdge x) ∧
        time c (body (r r')) t + pool w (S.children x) ≤ w x) :
    let cmd := doFor r' f bound (fun j => guard (j <ₛ r q.tail) (body j))
    Ink seedMem c d m (act c cmd m) (S.run l (S.keep (0,k))) ∧
      time c cmd m ≤ bound.work+7+24*k+w (0,k) := by
  have jobs : Jobs S (fun x => x.1+x.2 ≤ k) (S.keep (0,k)) := by
    unfold Schedule.keep;split
    · rename_i e;simpa [Jobs] using e
    simp [Jobs]
  have bill0 : bill S (S.keep (0,k)) ≤ k := by
    unfold Schedule.keep;split <;> simp [bill,enough]
  have pool0 : pool w (S.keep (0,k)) ≤ w (0,k) := by
    unfold Schedule.keep;split <;> simp [pool]
  constructor
  · rw [←trim law jobs bill0 more]
    apply simulate hq law r' f hr ne he hk lim body P init reset p jobs bill0
    intro i t x ys s e b h l a
    obtain ⟨next,tape,ink,_⟩ := step i t x ys s e b h l a
    exact ⟨next,tape,ink⟩
  refine (queue_time hq law r' f hr ne he hk lim body P init reset p jobs bill0 w ?_).trans
    (Nat.add_le_add_left pool0 _)
  intro i t x ys s e b h l a
  obtain ⟨next,tape,_,work⟩ := step i t x ys s e b h l a
  exact ⟨next,tape,work⟩

def medianCredit (x : Pair) := 8192*(x.2*Nat.clog 2 x.2)
theorem mid_split (a k : ℕ) (p : ℕ → ℕ) (hk : 1 < k) :
    8192*k + pool medianCredit ((mid p).children (a,k)) ≤ medianCredit (a,k) := by
  let b := Nat.clog 2 k
  have pos : 0 < b := Nat.clog_pos (by decide) hk
  have pow : k ≤ 2^(b-1)*2 := by
    rw [←pow_succ,Nat.sub_add_cancel pos]
    exact (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  have half (u : ℕ) (hu : u ≤ k/2) : u * Nat.clog 2 u ≤ u*(b-1) :=
    Nat.mul_le_mul_left _ ((Nat.clog_le_iff_le_pow (by decide)).mpr (by omega))
  have h1 := half (k/2) le_rfl
  have h2 := half (k-k/2-1) (by omega)
  have e : k/2*(b-1)+(k-k/2-1)*(b-1) ≤ k*(b-1) := by
    rw [←Nat.add_mul];exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_sub k b 1,Nat.mul_one] at e
  have kb : k ≤ k*b := Nat.le_mul_of_pos_right k pos
  simp only [mid,pool,medianCredit,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  unfold b at *
  omega
end ShortcutRAM.Fast
