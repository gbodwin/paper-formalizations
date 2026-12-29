import LocalError.RelaxTable
namespace LocalError.DP
open SimpleGraph Finset Network Ordered
variable {V : Type} [DecidableEq V] {N : Network V} {s t : V}
  {w : Sym2 V → ℚ} {vs : List V} {H : Finset (Sym2 V)} {k h b : ℕ}

def OK (H : Finset (Sym2 V)) (h b : ℕ) (p : N.G.Walk s t) :=
  p.length ≤ h ∧ missing H p ≤ b

def Best (H : Finset (Sym2 V)) (w : Sym2 V → ℚ) (h b : ℕ)
    (o : Option (N.G.Walk s t)) :=
  (∀ p, o = some p → OK H h b p) ∧
  ∀ p : N.G.Walk s t, OK H h b p → ∃ r, o = some r ∧ score w r ≤ score w p

theorem select_best (xs : List (N.G.Walk s t))
    (hs : ∀ p ∈ xs, OK H h b p)
    (hc : ∀ p : N.G.Walk s t, OK H h b p → ∃ r ∈ xs, score w r ≤ score w p) :
    Best H w h b (chooseMin (score w) xs) := by
  constructor
  · intro p hp
    obtain ⟨l,r,he,_⟩ := (first_min _ _ hp).2
    exact hs p (by rw [he];simp)
  intro p hp
  obtain ⟨r,hr,hle⟩ := hc p hp
  cases he : chooseMin (score w) xs with
  | none =>
    rw [(empty_iff ..).mp he] at hr
    contradiction
  | some a => exact ⟨a,rfl,((first_min _ _ he).1 r hr).trans hle⟩

theorem stop_ok (p : N.G.Walk s t) (hp : p ∈ stop N.G s t) : OK H h b p := by
  by_cases he : s = t
  · subst t
    rw [stop,dite_eq_left (rfl : s = s),List.mem_singleton] at hp
    subst p
    simp [OK]
  simp [stop,he] at hp

omit [DecidableEq V] in
theorem prepend {v : V} {p r : N.G.Walk v t} (a : N.G.Adj s v)
    (hl : score w r ≤ score w p) : score w (.cons a r) ≤ score w (.cons a p) := by
  simp only [score,Prod.Lex.le_iff,ofLex_toLex,price,Walk.edges_cons,List.map_cons,
    List.sum_cons,Walk.length_cons] at hl ⊢
  rcases hl with hl|⟨he,hh⟩
  · exact .inl (add_lt_add_right hl _)
  exact .inr ⟨congrArg (_+·) he,Nat.succ_le_succ hh⟩

variable [DecidableRel N.G.Adj]

theorem next_best (hv : ∀ v, v ∈ vs) (T : Cache N.G t)
    (ih : ∀ v c, c ≤ k → Best H w h c (fetch (v,c) T))
    (s : V) (hb : b ≤ k) :
    Best H w (h+1) b (chooseMin (score w) (options H vs T s b)) := by
  apply select_best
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
    refine ⟨.cons a r,List.mem_append_right _ (List.mem_filterMap.mpr ⟨v,hv v,?_⟩),prepend a hm⟩
    simp [extend,a,hc',hr]

theorem sweep_best (hv : ∀ v, v ∈ vs) (hb : b ≤ k) :
    Best H w h b (fetch (s,b) (sweep N.G vs w H t k h).rows) := by
  induction h generalizing s b with
  | zero =>
    simp only [sweep,fetch_tab (in_states hv s hb)]
    apply select_best _ (fun p he => stop_ok p he)
    intro p hp
    cases p with
    | nil => exact ⟨.nil,by simp [stop],le_rfl⟩
    | cons => simp [OK] at hp
  | succ h ih =>
    simp only [sweep,fetch_tab (in_states hv s hb)]
    exact next_best hv _ (fun _ _ h => ih h) s hb

end LocalError.DP
