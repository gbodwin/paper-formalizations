import KeyMath
namespace GraphRegularity.Gate.Key
open Machine DPTime
theorem packEq {w : ℕ} (l t : List ℚ) (hl : ∀ x ∈ l, Good w x) (ht : ∀ x ∈ t, Good w x)
    (h : l.length = t.length) :
    packed w l = packed w t ↔ l.map (fun x => ⌊x⌋₊) = t.map (fun x => ⌊x⌋₊) := by
  induction l generalizing t with
  | nil => cases t <;> simp_all
  | cons a l ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      have d := ih t (fun x p => hl x (by simp [p])) (fun x p => ht x (by simp [p])) h
      simp only [packed,List.reverse_inj,List.flatMap_cons,List.map_cons,List.cons.injEq] at d ⊢
      constructor
      · intro e
        have z := List.append_inj_left e (by simp)
        have q := congrArg val z
        rw [exactBits (small (hl a (by simp))),exactBits (small (ht b (by simp)))] at q
        exact ⟨q,d.mp (List.append_inj_right e (by simp))⟩
      · rintro ⟨u,v⟩
        rw [u,d.mpr v]

variable {n r b D : ℕ} {w : DistQ n} (C : Fin r → Cut (Fin n)) {U X Y : Finset (Fin n)}
def code (b : ℕ) (w : DistQ n) (D : ℕ) (U X : Finset (Fin n)) :=
  packed (width n b) (vals C U X w D)
def size (n r b : ℕ) := (r*2+1)*width n b
@[simp] theorem sizeEq (b : ℕ) (w : DistQ n) (D : ℕ) (U X : Finset (Fin n)) :
    (code C b w D U X).length = size n r b := by simp [code,vals,size]
theorem allGood (h : Input b D w) (hx : X ⊆ U) :
    ∀ x ∈ vals C U X w D, Good (width n b) x := by
  intro x g
  rcases List.mem_cons.mp g with e|m
  · subst x; exact good (countBound X b) (by rw [countValue]; positivity)
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact good (fieldBound C h U X i) (ratio C h hx i).1
theorem floorList (h : Input b D w) (hx : X ⊆ U) :
    (vals C U X w D).map (fun x => ⌊x⌋₊) =
    X.card :: (indices r).map (fun i => ((qCode w C D U X).2 i).val) := by
  simp only [vals,List.map_cons,countValue,Nat.floor_natCast,List.map_map]
  exact congrArg (List.cons X.card) (List.map_congr_left fun i _ => (ratio C h hx i).2)

theorem exactKey (h : Input b D w) (hx : X ⊆ U) (hy : Y ⊆ U) :
    code C b w D U X = code C b w D U Y ↔ (TableRun.compareKeys w C D U X Y).1 = true := by
  rw [code,code,packEq _ _ (allGood C h hx) (allGood C h hy) (by simp [vals]),
    floorList C h hx,floorList C h hy,List.cons.injEq,List.map_inj_left,TableRun.cmp_iff,
    Prod.ext_iff,funext_iff]
  simp only [complete,forall_const,Fin.ext_iff]
  rfl
end GraphRegularity.Gate.Key
