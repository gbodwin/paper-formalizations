import PathDiscrepancy.Scale
import PathDiscrepancy.Counting

/-! The approved versions of §§9 and D. Encode a database as binary internal
edge values. Count each undirected edge once in the privacy adjacency norm. -/
namespace PathDiscrepancy.Ordered
open Finset Reconstruction
variable {V : Type*} [DecidableEq V]
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def bit (R : Type*) [Zero R] [One R] (Y : Finset V) (x : Word V) (v : V) : R :=
  if v ∈ Y ∧ x v then 1 else 0

theorem bit_nn (Y : Finset V) (x : Word V) (v : V) : 0 ≤ bit R Y x v := by
  unfold bit
  split <;> simp

theorem bit_one (Y : Finset V) (x : Word V) (v : V) : bit R Y x v ≤ 1 := by
  unfold bit
  split <;> simp

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem bit_sum (Y : Finset V) (x : Word V) (p : List V) (nd : p.Nodup) :
    (p.map (bit R Y x)).sum = (query Y p.toFinset x : R) := by
  rw [← List.sum_toFinset _ nd,query,Int.cast_sum]
  let b := fun v => if x v then (1:R) else 0
  calc
    _ = ∑ v ∈ p.toFinset ∩ Y, b v := by
      rw [← filter_mem_eq_inter, sum_filter]
      exact sum_congr rfl fun v _ => by by_cases h : v ∈ Y <;> simp [b,bit,h]
    _ = _ := by
      rw [inter_comm, ← filter_mem_eq_inter,sum_filter]
      exact sum_congr rfl fun v _ => by
        by_cases h : v ∈ p.toFinset <;> cases h' : x v <;> simp [incidence,b,h,h']

def datum (w : V → V → R) (Y : Finset V) (x : Word V) (e : V × V) :=
  price w (bit R Y x) (e.1,false) (e.2,true)

/-- Applies to APSD with scaled connectors and to ASRQ with zero connector data. -/
theorem adjacent (E : Finset (V × V)) (w : V → V → R) (Y : Finset V) (x : Word V) (i : V) :
    ∑ e ∈ E, |datum w Y x e - datum w Y (Reconstruction.flip i x) e| ≤ 1 := by
  calc
    _ ≤ ∑ e ∈ E, (if e = (i,i) then (1:R) else 0) := by
      apply sum_le_sum
      rintro ⟨a,b⟩ _
      by_cases ab : a = b
      · subst b
        by_cases ai : a = i
        · subst a
          by_cases m : i ∈ Y <;> cases hx : x i <;> simp [datum,price,bit,Reconstruction.flip,m,hx]
        · simp [datum,price,bit,Reconstruction.flip,ai]
      · have ne : (a,b) ≠ (i,i) := by simp only [ne_eq,Prod.mk.injEq]; grind
        simp [datum,price,ab,ne]
    _ ≤ 1 := by rw [sum_ite_eq']; split <;> simp

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem recover (w : V → V → R) (Y : Finset V) (x : Word V) (p : List V) (nd : p.Nodup) :
    cost (price w (bit R Y x)) (lift p) - cost w p = (query Y p.toFinset x : R) := by
  rw [lift_cost _ _ _ nd,bit_sum _ _ _ nd,add_sub_cancel_left]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem asrq (Y : Finset V) (x : Word V) (p : List V) (nd : p.Nodup) :
    cost (price (fun _ _ => (0:R)) (bit R Y x)) (lift p) = (query Y p.toFinset x : R) := by
  have zero : cost (fun _ _ => (0:R)) p = 0 := by
    simpa only [zero_mul] using cost_scale (0:R) (fun _ _ : V => (0:R)) p
  simpa [zero] using recover (fun _ _ => (0:R)) Y x p nd

omit [IsStrictOrderedRing R] in
theorem price_nn {G : Finset (V × V)} {l : V → ℕ} {S : Finset V}
    {w : V → V → R} (pos : ∀ u v, baseAdj G l u v → 0 < w u v)
    {z : V → R} (nn : ∀ v, 0 ≤ z v) (u v : V × Bool)
    (h : adj (splitEdges S G l) u v) : 0 ≤ price w z u v := by
  unfold price
  split
  · exact nn _
  · next ne =>
    apply le_of_lt
    apply pos
    unfold adj at h
    split at h
    · exact .inl (connector (Ne.symm ne) h.2)
    · exact .inr (connector ne h.2)

variable [Fintype V]

/-- Each selected distance equals a public offset plus the indicated query.
The inequality tests every walk, including zero-cost internal excursions. -/
theorem apsd (G : Finset (V × V)) (l : V → ℕ) (w : V → V → R)
    (pos : ∀ u v, baseAdj G l u v → 0 < w u v) :
    ∃ c : R, 0 < c ∧ ∀ (S Y : Finset V) (x : Word V) (s t : V) (p : List V),
      p.toFinset ⊆ S → along G l p → uniqueSimple (baseAdj G l) w s t p →
      let a := adj (splitEdges S G l)
      let d := price (fun u v => c * w u v) (bit R Y x)
      uniqueSimple a d (s,false) (t,true) (lift p) ∧
      cost d (lift p) = c * cost w p + (query Y p.toFinset x : R) ∧
      ∀ q, route a (s,false) (t,true) q → cost d (lift p) ≤ cost d q := by
  obtain ⟨c,hc,h⟩ := ordered_split G l w pos
  refine ⟨c,hc,?_⟩
  intro S Y x s t p sub inc uniq
  have lifted := h S _ (bit_nn Y x) (bit_one Y x) s t p sub inc uniq
  refine ⟨lifted,?_,?_⟩
  · rw [lift_cost _ _ _ uniq.2.1,cost_scale,bit_sum _ _ _ uniq.2.1]
  intro q hq
  exact minimum_walk (price_nn (fun u v hu => mul_pos hc (pos u v hu)) (bit_nn Y x)) lifted hq

end PathDiscrepancy.Ordered
