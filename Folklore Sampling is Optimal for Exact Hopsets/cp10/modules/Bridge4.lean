import Attainment
namespace BH.Sample
variable {V : Type} {G : Network V} {u v : V} {w : ℝ} {l : List V}

def supportNet (G : Network V) := fun a b => ∃ c, G a b c

theorem recover {m : ℕ} (p : Directed (supportNet G) u v m) :
    ∃ w l, Route G u v w l := by
  induction p with
  | nil => exact ⟨_,_,.nil _⟩
  | cons e _ ih =>
    obtain ⟨c,hc⟩ := e
    obtain ⟨_,_,q⟩ := ih
    exact ⟨_,_,.cons hc q⟩

theorem approx_shortcut [Fintype V] (hg : Nonneg G) (hs : Single G)
    {H : Finset (V × V)} {D : ℕ} {ε : ℝ} (sol : Approx G H D ε) :
    Shortcut (supportNet G) H D := by
  constructor
  · intro e he
    obtain ⟨w,⟨l,p⟩,_⟩ := sol.1 e he
    exact ⟨_,forget (fun a => ⟨_,a⟩) p⟩
  rintro x y ⟨m,h⟩
  obtain ⟨_,_,r⟩ := recover h
  obtain ⟨c,hc⟩ := attained hg hs r
  obtain ⟨_,_,p,len,_⟩ := sol.2 x y c hc
  exact ⟨_,len,forget (fun a => a.imp (fun e => ⟨_,e⟩) (fun e => e.1)) p⟩

def lifted4 (G : Network V) (K : ℝ) : Network V :=
  fun x y w => ∃ c, (G x y c ∨ G y x c) ∧ w = c+K

theorem lift_forward (K : ℝ) (r : Route G u v w l) :
    Route (lifted4 G K) u v (w+l.length*K) l := by
  induction r with
  | nil => simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero]; exact .nil _
  | @cons u v t x y l e _ ih =>
    rw [List.length_cons,Nat.cast_succ,show x+y+((l.length:ℝ)+1)*K = (x+K)+(y+l.length*K) by ring]
    exact .cons ⟨_,Or.inl e,rfl⟩ ih

def Increases (G : Network V) (h : V → ℕ) := ∀ ⦃u v c⦄, G u v c → h v = h u+1

theorem directs {h : V → ℕ} (hg : Increases G h) (r : Route G u v w l) :
    h v = h u + l.length := by
  induction r with
  | nil => simp
  | cons e _ ih => rw [List.length_cons,ih,hg e];omega

theorem lift_cost {K : ℝ} {h : V → ℕ} (hg : Increases G h) (nn : Nonneg G)
    (r : Route (lifted4 G K) u v w l) :
    l.length*K ≤ w ∧ h v ≤ h u + l.length ∧
    (h v = h u + l.length → ∃ c, Route G u v c l ∧ w = c+l.length*K) := by
  induction r with
  | nil => simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero]; exact ⟨le_rfl,le_rfl,fun _ => ⟨0,.nil _,rfl⟩⟩
  | @cons u v t x y l e _ ih =>
    obtain ⟨c,he,rfl⟩ := e
    rw [List.length_cons,Nat.cast_succ]
    have n : 0 ≤ c := he.elim (fun e => nn e) (fun e => nn e)
    have low : ((l.length:ℝ)+1)*K ≤ c+K+y := by linarith [ih.1]
    rcases he with a|b
    · have step := hg a
      refine ⟨low,by omega,?_⟩
      intro ht
      obtain ⟨w,p,hw⟩ := ih.2.2 (by omega)
      exact ⟨c+w,.cons a p,by rw [hw];ring⟩
    have step := hg b
    exact ⟨low,by omega,fun _ => by omega⟩

theorem symmetrize4 {h : V → ℕ} {W : ℝ} (hg : Increases G h) (nn : Nonneg G)
    (p : Route G u v w l) (budget : w ≤ W) (min : MinCost G u v w)
    {s : List V} {d : ℝ} (q : Route (lifted4 G (W+1)) u v d s)
    (cheap : d ≤ w+l.length*(W+1)) :
    d = w+l.length*(W+1) ∧ Route G u v w s := by
  obtain ⟨cost,len,tight⟩ := lift_cost hg nn q
  have h₁ := directs hg p
  have eq : h v = h u + s.length := by
    by_contra ne
    have step : (l.length:ℝ)+1 ≤ s.length :=
      by exact_mod_cast (show l.length+1 ≤ s.length by omega)
    have pos := nonneg nn p
    linarith [mul_le_mul_of_nonneg_right step (by linarith : 0 ≤ W+1)]
  have same : s.length = l.length := by omega
  obtain ⟨c,r,e⟩ := tight eq
  rw [same] at e
  have ec : c = w := by linarith [min.2 c s r]
  subst c
  exact ⟨e,r⟩

theorem symmetrize_uniform [Fintype V] {h : V → ℕ} (hg : Increases G h) (nn : Nonneg G) :
    ∃ K : ℝ, 0 < K ∧ ∀ u v w l, Route G u v w l → MinCost G u v w →
      Route (lifted4 G K) u v (w+l.length*K) l ∧
      ∀ s d, Route (lifted4 G K) u v d s → d ≤ w+l.length*K →
        d = w+l.length*K ∧ Route G u v w s := by
  classical
  let cost := fun z : V × V => if t : ∃ w, MinCost G z.1 z.2 w then t.choose else (0:ℝ)
  let W := ∑ z, cost z
  have pos (z : V × V) : 0 ≤ cost z := by
    unfold cost
    split
    · rename_i e
      obtain ⟨_,r⟩ := e.choose_spec.1
      exact nonneg nn r
    exact le_rfl
  have nw : 0 ≤ W := Finset.sum_nonneg fun z _ => pos z
  refine ⟨W+1,by linarith,?_⟩
  intro u v w l p m
  refine ⟨lift_forward _ p,?_⟩
  have le : cost (u,v) ≤ W := Finset.single_le_sum (f:=cost) (fun z _ => pos z)
    (Finset.mem_univ (u,v))
  have bounded : w ≤ W := by
    apply le_trans _ le
    have e : ∃ c, MinCost G (u,v).1 (u,v).2 c := ⟨w,m⟩
    unfold cost
    simp only [e,↓reduceDIte]
    obtain ⟨s,r⟩ := e.choose_spec.1
    exact m.2 _ s r
  exact fun _ _ q cheap => symmetrize4 hg nn p bounded m q cheap

end BH.Sample
