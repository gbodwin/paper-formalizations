import LocalError.FourMap
namespace LocalError.Pairwise
open SimpleGraph Finset Network Ordered DP
variable {V : Type} [DecidableEq V] {N : Network V} {s t : V}
  {w : Sym2 V → ℚ} {vs : List V} {H : Finset (Sym2 V)} {k h b : ℕ}

def key {G : SimpleGraph V} (w : Sym2 V → ℚ) (p : G.Walk s t) :=
  toLex (price w p,Ordered.top w p)

def peakSweep (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (H : Finset (Sym2 V)) (t : V) (k : ℕ) : ℕ → Stage G t
  | 0 => ⟨tab (states vs k) (fun i => chooseMin (key w) (stop G i.1 t)),0⟩
  | h+1 =>
    let prev := peakSweep G vs w H t k h
    let rows := tab (states vs k) (fun i =>
      chooseMin (key w) (options H vs prev.rows i.1 i.2))
    ⟨rows,prev.slots + rows.length*vs.length⟩

theorem peakSweep_charge (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (H : Finset (Sym2 V)) (t : V) (k h : ℕ) :
    (peakSweep G vs w H t k h).slots = h * (vs.length * (k+1) * vs.length) := by
  induction h with
  | zero => simp [peakSweep]
  | succ h ih => simp [peakSweep,ih,tab,states,Nat.succ_mul,List.product, List.length_flatMap]
def Optimal (H : Finset (Sym2 V)) (w : Sym2 V → ℚ) (h b : ℕ)
    (o : Option (N.G.Walk s t)) :=
  (∀ p, o = some p → OK H h b p) ∧
  ∀ p : N.G.Walk s t, OK H h b p → ∃ r, o = some r ∧ key w r ≤ key w p

theorem pick_best (xs : List (N.G.Walk s t))
    (hs : ∀ p ∈ xs, OK H h b p)
    (hc : ∀ p : N.G.Walk s t, OK H h b p → ∃ r ∈ xs, key w r ≤ key w p) :
    Optimal H w h b (chooseMin (key w) xs) := by
  constructor
  · intro p hp
    obtain ⟨l,r,he,_⟩ := (first_min _ _ hp).2
    exact hs p (by rw [he];simp)
  intro p hp
  obtain ⟨r,hr,hle⟩ := hc p hp
  cases he : chooseMin (key w) xs with
  | none =>
    rw [(empty_iff ..).mp he] at hr
    contradiction
  | some a => exact ⟨a,rfl,((first_min _ _ he).1 r hr).trans hle⟩

theorem prepend_peak {v : V} {p r : N.G.Walk v t} (a : N.G.Adj s v)
    (hl : key w r ≤ key w p) : key w (.cons a r) ≤ key w (.cons a p) := by
  simp only [key,Prod.Lex.le_iff,ofLex_toLex,price,Walk.edges_cons,List.map_cons,
    List.sum_cons,Ordered.top, List.toFinset_cons,fold_insert_idem] at hl ⊢
  rcases hl with hl|⟨he,hh⟩
  · exact .inl (add_lt_add_right hl _)
  exact .inr ⟨congrArg (_+·) he,max_le_max le_rfl hh⟩

variable [DecidableRel N.G.Adj]

theorem step_best (hv : ∀ v, v ∈ vs) (T : Cache N.G t)
    (ih : ∀ v c, c ≤ k → Optimal H w h c (fetch (v,c) T))
    (s : V) (hb : b ≤ k) :
    Optimal H w (h+1) b (chooseMin (key w) (options H vs T s b)) := by
  apply pick_best
  · intro p hp
    rcases List.mem_append.mp hp with hm|hm
    · exact stop_ok p hm
    obtain ⟨v,_,ha⟩ := List.mem_filterMap.mp hm
    unfold extend at ha
    split at ha
    next a =>
      split at ha
      next hc =>
        obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp ha
        have hh := (ih v _ (Nat.sub_le b (toll H s v) |>.trans hb)).1 q hq
        exact ⟨by simpa using hh.1,by rw [toll_eq]; have := hh.2; omega⟩
      · contradiction
    · contradiction
  intro p hp
  cases p with
  | nil => exact ⟨.nil,List.mem_append_left _ (by simp [stop]),le_rfl⟩
  | @cons s v t a q =>
    obtain ⟨hl,hc⟩ := hp
    rw [toll_eq] at hc
    have hc' : toll H s v ≤ b := by omega
    obtain ⟨r,hr,hm⟩ := (ih v _ (Nat.sub_le b (toll H s v) |>.trans hb)).2 q
      ⟨by simpa using hl,by omega⟩
    refine ⟨.cons a r,List.mem_append_right _ (List.mem_filterMap.mpr ⟨v,hv v,?_⟩),prepend_peak a hm⟩
    simp [extend,a,hc',hr]

theorem peakSweep_best (hv : ∀ v, v ∈ vs) (hb : b ≤ k) :
    Optimal H w h b (fetch (s,b) (peakSweep N.G vs w H t k h).rows) := by
  induction h generalizing s b with
  | zero =>
    simp only [peakSweep,fetch_tab (in_states hv s hb)]
    apply pick_best _ (fun p he => stop_ok p he)
    intro p hp
    cases p with
    | nil => exact ⟨.nil,by simp [stop],le_rfl⟩
    | cons => simp [OK] at hp
  | succ h ih =>
    simp only [peakSweep,fetch_tab (in_states hv s hb)]
    exact step_best hv _ (fun _ _ h => ih h) s hb


end LocalError.Pairwise
