import VoteWork
namespace LightEFTSpanners.NativeWeighted.Layers.Sampler
open Finset LightSpanners.FiniteSampling FiniteProbability
open scoped NNReal
variable {n m q b f a : ℕ}
variable {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {t : ℝ≥0}
variable {A H : Ids m} {T : Fin (q+1) → Ids m} {es R : List (Fin m)} {e : Fin m}
attribute [local instance] Classical.propDecidable
variable {d : Rows n m} {r : ℚ}
open Raw Raw.Binary CorrectedRuntime


def costed (d : Rows n m) (r : ℚ) (b f a x : ℕ) (T : Fin (q+1) → Ids m) :
    (l : List (Fin m)) → Tape m q a l.length → List (Fin m) × ℕ :=
  List.rec (motive := fun l => Tape m q a l.length → List (Fin m) × ℕ)
    (fun _ => ([],0)) (fun e _ prev z =>
      let y := prev fun i => z i.succ
      let c := ∑ i, ∑ j, queryCharge d r b x (T i) e y.1.toFinset (z 0 i j)
      (choose d r b f T e y.1 (z 0), y.2+c))

theorem trace_spec {x : ℕ} (hd : Represents d G w A b) (hr : Fits b r) (ht : (r:ℝ) = (t:ℝ))
    (hb : Cover G A H q T) (hs : ∀ j ∈ es, j ∈ A)
    (hn : n+1 ≤ x) (hm : m+1 ≤ x) (hw : b ≤ x) (z : Tape m q a es.length) :
    let y := costed d r b f a x T es z
    y.1 = execute d r b f a T es z ∧ y.1.toFinset ⊆ A ∧
    y.2 ≤ es.length*((q+1)*(a*capTest x)) := by
  induction es with
  | nil => simp [costed,execute]
  | cons e l ih =>
    let y := costed d r b f a x T l (fun i => z i.succ)
    have he := hs e List.mem_cons_self
    obtain ⟨hy,hU,hc⟩ := ih (fun j hj => hs j (List.mem_cons_of_mem _ hj)) (fun i => z i.succ)
    have htst : ∀ i, ∑ j, queryCharge d r b x (T i) e y.1.toFinset (z 0 i j) ≤ a*capTest x := by
      intro i
      simpa using sum_le_sum (s:=univ) (fun j _ => query_cost hd hr ht he
        ((hb.subset i).trans hb.seed) hU hn hm hw (z 0 i j))
    have hsum : ∑ i, ∑ j, queryCharge d r b x (T i) e y.1.toFinset (z 0 i j) ≤
        (q+1)*(a*capTest x) := by
      simpa using sum_le_sum (s:=univ) (fun i _ => htst i)
    refine ⟨?_,?_,?_⟩
    · exact congrArg (fun R => choose d r b f T e R (z 0)) hy
    · change (choose d r b f T e y.1 (z 0)).toFinset ⊆ A
      unfold choose
      dsimp only
      split
      · rw [List.toFinset_cons];exact insert_subset he hU
      · exact hU
    · rw [List.length_cons,Nat.succ_mul]
      exact Nat.add_le_add hc hsum

def overhead (x m q a l u : ℕ) :=
  let v := volume m q a l
  v*u + (v+1+x*x+x)*64*arithmeticFee (register x)

theorem all_tapes {x s : ℕ} (hd : Represents d G w A b) (hr : Fits b r) (ht : (r:ℝ) = (t:ℝ))
    (hb : Cover G A H q T) (hs : ∀ j ∈ es, j ∈ A) (hl : es.length ≤ m)
    (hq : q < m) (hf : 2*f ≤ q) (hx : size n m ≤ x) (hw : b ≤ x) (hc : s ≤ x) :
    let a := reps (size n m) s
    let u := bits (size n m) m q a es.length f s
    let dec := unpack m q a es.length u f
    ∀ z : Bits m q a es.length u,
    overhead x m q a es.length u + (costed d r b f a x T es (dec.value z)).2 ≤ budget x := by
  intro a u dec z
  obtain ⟨ha,hv,_,hu,_⟩ := dimensions hx hl hq hf hc
  have hn : n+1 ≤ x := by unfold size at hx;omega
  have hm : m+1 ≤ x := by unfold size at hx;omega
  have hh := (trace_spec (f:=f) hd hr ht hb hs hn hm hw (dec.value z)).2.2
  apply Nat.add_le_add
  · unfold overhead
    dsimp only
    apply Nat.add_le_add hu
    gcongr
  · refine hh.trans ?_
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ ha))

end LightEFTSpanners.NativeWeighted.Layers.Sampler
