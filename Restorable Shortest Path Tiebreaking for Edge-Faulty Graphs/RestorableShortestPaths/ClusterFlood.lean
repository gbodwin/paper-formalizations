import RestorableShortestPaths.PaddedLayers
import RestorableShortestPaths.CorePreserver

/-! # Synchronous local flooding of center labels

Each center initializes one packed natural-number label. A vertex broadcasts
its current label once per round. A receiver adds the hop stride to each
neighbor's offer and keeps the least of its previous label and these offers.
Every label is witnessed by an actual walk in the input graph.
-/

namespace RestorableShortestPaths.Schedule.Padding.Flood

variable {n : Nat}
abbrev Ports (n : Nat) := Fin n → Finset (Fin n)

def offers (N : Ports n) (s : Fin n → Nat) (b : Nat) (v : Fin n) :=
  insert (s v) ((N v).image fun x => s x + b)

def step (N : Ports n) (b : Nat) (s : Fin n → Nat) (v : Fin n) :=
  (offers N s b v).min' (Finset.insert_nonempty ..)

def run (N : Ports n) (b : Nat) (s : Fin n → Nat) : Nat → Fin n → Nat
  | 0 => s
  | t+1 => step N b (run N b s t)

theorem stays (N : Ports n) (b : Nat) (s : Fin n → Nat) (v : Fin n) :
    step N b s v ≤ s v := Finset.min'_le _ _ (Finset.mem_insert_self ..)

theorem receives {N : Ports n} (b : Nat) (s : Fin n → Nat) {u v : Fin n} (h : u ∈ N v) :
    step N b s v ≤ s u+b := Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨u,h,rfl⟩))

theorem below_initial (N : Ports n) (b : Nat) (s : Fin n → Nat) (t : Nat) (v : Fin n) :
    run N b s t v ≤ s v := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (stays ..).trans ih

variable {N : Ports n} {G : Graph (Fin n)} {b : Nat} {s : Fin n → Nat}

theorem witness (hN : ∀ v u, u ∈ N v ↔ G.adj v u) (v : Fin n) (t : Nat) :
    ∃ i p, Walk G v i p ∧ p.length ≤ t ∧ run N b s t v = s i+p.length*b := by
  induction t generalizing v with
  | zero => exact ⟨v,[],.nil _,le_rfl,by simp [run]⟩
  | succ t ih =>
    have hm := Finset.min'_mem (offers N (run N b s t) b v) (Finset.insert_nonempty ..)
    change run N b s (t+1) v ∈ insert _ _ at hm
    rcases Finset.mem_insert.mp hm with he|hn
    · obtain ⟨i,p,hp,hl,hw⟩ := ih v
      exact ⟨i,p,hp,by omega,he.trans hw⟩
    · obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hn
      obtain ⟨i,p,hp,hl,hw⟩ := ih u
      refine ⟨i,(v,u)::p,Walk.cons ((hN v u).mp hu) hp,by simpa using hl,?_⟩
      rw [← he,hw,List.length_cons,Nat.succ_mul,Nat.add_assoc]

theorem dominates (hN : ∀ v u, u ∈ N v ↔ G.adj v u) {t : Nat} {v i : Fin n} {p : Route (Fin n)}
    (hw : Walk G v i p) (hl : p.length ≤ t) : run N b s t v ≤ s i+p.length*b := by
  induction t generalizing v p with
  | zero =>
    have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst p
    cases hw
    simp [run]
  | succ t ih =>
    cases hw with
    | nil => simpa using below_initial N b s (t+1) i
    | cons he hp =>
      rw [List.length_cons,Nat.succ_mul,← Nat.add_assoc]
      exact (receives b _ ((hN ..).mpr he)).trans (Nat.add_le_add_right
        (ih hp (by simpa using hl)) b)

/-- Once the maximum initial label fits below (R+1) strides, a walk longer
than R can never offer a cheaper label. This bound is independent of the
diameter and uses only the source word size. -/
theorem finished (hN : ∀ v u, u ∈ N v ↔ G.adj v u) {R : Nat}
    (hs : ∀ v, s v < (R+1)*b) {v i : Fin n} {p : Route (Fin n)}
    (hw : Walk G v i p) : run N b s R v ≤ s i+p.length*b := by
  by_cases h : p.length ≤ R
  · exact dominates hN hw h
  · have hh := Nat.mul_le_mul_right b (show R+1 ≤ p.length by omega)
    exact (below_initial N b s R v).trans ((hs v).le.trans (hh.trans (Nat.le_add_left ..)))

def label {q : Nat} (b : Nat) (a : Delays n q) (i : Fin n) :=
  (b*((a i).val+1).log2)*n+i.val

theorem label_bound {q : Nat} (b : Nat) (a : Delays n q) (i : Fin n) :
    label b a i < (b*q.log2+1)*n := by
  have hh : ((a i).val+1).log2 ≤ q.log2 := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt h)
    have h₂ : 2^((a i).val+1).log2 ≤ (a i).val+1 := Nat.log2_self_le (by omega)
    have h₃ : q < 2^(q.log2+1) := Nat.lt_log2_self
    omega
  have hu := Nat.mul_le_mul_right n (Nat.mul_le_mul_left b hh)
  unfold label
  rw [Nat.succ_mul]
  omega

/-- The winning center is the low-order identifier of the minimum label.
For disconnected graphs the distance sentinel lies beyond every candidate. -/
noncomputable def hops (G : Graph (Fin n)) (R : Nat) (v i : Fin n) : Nat := (distance G v i).getD (R+1)

theorem center_label {q : Nat} (stride : Nat) (a : Delays n q) (v : Fin n)
    (hN : ∀ v u, u ∈ N v ↔ G.adj v u) :
    let R := stride*q.log2
    let x := run N n (label stride a) R v
    ∃ (i : Fin n), x % n = i.val ∧
      ∀ j, score stride (hops G R v) a i ≤ score stride (hops G R v) a j := by
  classical
  intro R x
  obtain ⟨i,p,hp,_,he⟩ := witness (b := n) (s := label stride a) hN v R
  change x = label stride a i + p.length*n at he
  have hpos : 0 < n := by have := v.isLt; omega
  have hr : ∃ l, Shortest G v i l := hp.reach.shortest
  obtain ⟨l,hl⟩ := hr
  have he₂ : ∀ (j : Fin n) (r : Route (Fin n)), Walk G v j r → x ≤ label stride a j+r.length*n :=
    fun _ _ hw => finished hN (label_bound stride a) hw
  have len : p.length = l.length := by
    have hm := he₂ i l hl.walk
    rw [he] at hm
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hm) hpos) (hl.min _ hp)
  have hx : x = (score stride (hops G R v) a i)*n+i.val := by
    rw [he,len]
    simp only [score,hops,hl.distance,Option.getD_some,label,Nat.add_mul]
    omega
  refine ⟨i,?_,?_⟩
  · rw [hx,Nat.mul_comm _ n,Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt]
  intro j
  by_cases hj : Reach G v j
  · obtain ⟨r,hw⟩ := hj.shortest
    have hm := he₂ j r hw.walk
    rw [hx] at hm
    have hj' : label stride a j+r.length*n = score stride (hops G R v) a j * n + j.val := by
      simp only [score,hops,hw.distance,Option.getD_some,label,Nat.add_mul]
      omega
    rw [hj'] at hm
    by_contra! hh
    have hh' := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hh)
    rw [Nat.succ_mul] at hh'
    omega
  · have hm := (below_initial N n (label stride a) R v).trans_lt (label_bound stride a v)
    change x < (R+1)*n at hm
    rw [hx] at hm
    have hv : score stride (hops G R v) a i < R+1 := by
      by_contra! h
      have hh := Nat.mul_le_mul_right n h
      omega
    apply hv.le.trans
    simp only [score,hops,distance_unreachable hj,Option.getD_none]
    omega

end RestorableShortestPaths.Schedule.Padding.Flood
