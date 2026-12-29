import WSScan
open GraphRegularity GraphRegularity.PositiveSelector GraphRegularity.Machine GraphRegularity.Cost
open NotesBridge
namespace SelectorRun.WS
variable {n s : ℕ} {P : Point n}

def maskW (s : ℕ) (t : ℚ) (f : Fin n → ℚ) : Run (Fin n → Bool) :=
  let a := Vector.ofFn fun i => leW s t (f i)
  (fun i => a[i].1, ((List.finRange n).map fun i => a[i].2).sum)

theorem mask_spec {t : ℚ} {f : Fin n → ℚ} (ht : Bits s (t:ℝ)) (hf : ∀ i, Bits s (f i:ℝ)) :
    (maskW s t f).1 = (fun i => decide (t ≤ f i)) ∧
    (maskW s t f).2 ≤ n*cmpTime s := by
  constructor
  · funext i; simpa [maskW] using (cmp ht (hf i)).1
  · have a := list_charge (List.finRange n) (fun i => (leW s t (f i)).2)
      (fun i _ => (cmp ht (hf i)).2)
    simpa [maskW] using a

def cutW (s : ℕ) (P : Point n) : List ℚ → Run (List (Pair n))
  | [] => ([],0)
  | t::ts =>
    let tail := cutW s P ts
    if 0 < t.num then
      let x := maskW s t P.x
      let y := maskW s t P.y
      ((x.1,y.1)::tail.1,tail.2+(x.2+y.2+1))
    else (tail.1,tail.2+1)

def perCut (n s : ℕ) := n*cmpTime s+n*cmpTime s+1

theorem cut_spec (hp : ∀ k, Bits s (LP.read P k:ℝ)) (ts : List ℚ)
    (h : ∀ t ∈ ts, Bits s (t:ℝ)) :
    (cutW s P ts).1 = ((ts.filter fun t => decide (0 < t)).map fun t =>
      ((fun i => decide (t ≤ P.x i)),(fun j => decide (t ≤ P.y j)))) ∧
    (cutW s P ts).2 ≤ ts.length*perCut n s := by
  induction ts with
  | nil => simp [cutW]
  | cons t ts ih =>
    obtain ⟨e,g⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ht := h t (by simp)
    obtain ⟨u,v⟩ := mask_spec (f := P.x) ht (fun i => hp (.inl (true,i)))
    obtain ⟨j,k⟩ := mask_spec (f := P.y) ht (fun i => hp (.inl (false,i)))
    rw [cutW,List.filter_cons,List.length_cons,Nat.succ_mul]
    by_cases z : 0 < t
    · simp only [Rat.num_pos,z,↓reduceIte,decide_true,e,u,j,List.map_cons]
      exact ⟨trivial,Nat.add_le_add g (Nat.add_le_add_right (Nat.add_le_add v k) _)⟩
    · simp only [Rat.num_pos,z,↓reduceIte,decide_false,Bool.false_eq_true,e]
      exact ⟨trivial,Nat.add_le_add g (Nat.le_add_left 1 _)⟩

def masks (s : ℕ) (P : Point n) :=
  let a := unique (rawLevels P)
  let z := cutW s P a.1
  (z.1,a.2+z.2)

def maskTime (n s : ℕ) := 3*(2*n)^2+3*(2*n)+1+2*n*perCut n s

theorem masks_spec (hp : ∀ k, Bits s (LP.read P k:ℝ)) :
    (masks s P).1 = cuts P ∧ (masks s P).2 ≤ maskTime n s := by
  obtain ⟨e,t⟩ := cut_spec hp (rawLevels P).dedup (fun _ h =>
    LP.threshold_bits hp _ (List.mem_dedup.mp h))
  have he : (rawLevels P).length = 2*n := by simp [rawLevels,two_mul]
  have hg := (List.dedup_sublist (rawLevels P)).length_le.trans_eq he
  simp only [masks,unique_eq,he]
  exact ⟨e,Nat.add_le_add_left (t.trans (Nat.mul_le_mul_right _ hg)) _⟩

end SelectorRun.WS
