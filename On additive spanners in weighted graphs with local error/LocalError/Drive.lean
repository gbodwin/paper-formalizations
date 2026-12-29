import LocalError.Dispatch

namespace LocalError.Finish
open SimpleGraph Finset Network Ordered LocalError.Pairwise
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} [DecidableRel N.G.Adj]
  {vs : List V} {w : Sym2 V → ℚ} {d R : ℕ} {H : Edges V}

def record (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (H : Edges V) (m : ℕ) (z : V × V) : (V × V) × Job V × ℕ :=
  let T := peakSweep G vs w univ z.2 0 (Fintype.card V-1)
  let a := match DP.fetch (z.1,0) T.rows with
    | none => blank
    | some p =>
      let D := divide H p m
      ⟨Ordered.top w p,price w p,D.1,D.2⟩
  (z,a,T.slots)

def read (rows : List ((V × V) × Job V × ℕ)) (z : V × V) : Job V :=
  match rows.find? (fun r => decide (r.1 = z)) with
  | none => blank
  | some r => r.2.1

def rows (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (H : Edges V) (m : ℕ) (P : Finset (V × V)) :=
  (active vs P).map (record G vs w H m)

theorem lookup (hv : ∀ v, v ∈ vs) (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℚ) (H : Edges V) (m : ℕ) {P : Finset (V × V)}
    {z : V × V} (hz : z ∈ P) :
    read (rows G vs w H m P) z = job G vs w H m z := by
  have hm : z ∈ active vs P := List.mem_filter.mpr
    ⟨List.mem_product.mpr ⟨hv _,hv _⟩,decide_eq_true hz⟩
  unfold rows read
  split
  next h =>
    have hh := List.find?_eq_none.mp h _ (List.mem_map.mpr ⟨z,hm,rfl⟩)
    simp [record] at hh
  next a h =>
    have hh : a.1 = z := by simpa using List.find?_some h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    change x = z at hh
    subst x
    rfl

theorem drive (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (L : N.Light d H) (m : ℕ) (six : Bool) (ε : ℚ) (he : 0 ≤ (ε:ℝ))
    (hr : 8 ≤ R*(ε:ℝ)) (P : Finset (V × V)) (I : Edges V) (inc : H ⊆ I)
    (vi : N.Valid I) (D : V × V → Job V)
    (ok : ∀ z ∈ P, D z = job N.G vs w H m z)
    (paid : ∀ z ∈ P, (D z).paid ⊆ I) :
    let J := (dispatch N.G vs w D (base six+ε) P.card P I).edges
    let M := scale six d*(m+1)
    N.Spans P J (base six+(ε:ℝ)) ∧
      M*J.card ≤ M*I.card+72*(Fintype.card V*(Fintype.card V*(R+1))) := by
  let c := (base six:ℚ)+ε
  let M := scale six d*(m+1)
  let B := Fintype.card V*(Fintype.card V*(R+1))
  have action (z) (hz : z ∈ P) := job_spec hv hw L m six ε he hr z
  have aux (j : ℕ) (Q : Finset (V × V)) (hq : Q ⊆ P) (hj : Q.card = j)
      (K : Edges V) (ik : I ⊆ K) (vk : N.Valid K)
      (u : ℝ) (hu : ∀ z ∈ Q, u ≤ ((D z).peak:ℝ)) :
      let J := (dispatch N.G vs w D c j Q K).edges
      K ⊆ J ∧ N.Spans Q J (base six+(ε:ℝ)) ∧
        M*J.card+72*N.score K R ε u ≤ M*K.card+72*B := by
    induction j generalizing Q K u with
    | zero =>
      have hz := card_eq_zero.mp hj
      subst Q
      exact ⟨Subset.rfl,⟨vk,by simp⟩,Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (score_bound N K R ε u)) _⟩
    | succ j ih =>
      obtain ⟨z,hz,hmin,hl⟩ := next_job hv D (P := Q) (by omega)
      let W := ((D z).peak:ℝ)
      let A := visit N.G vs w c K z (D z)
      have hs := action z (hq hz)
      rw [← ok z (hq hz)] at hs
      obtain ⟨va,ka,hpay,hg⟩ := hs.2.2.2 K (inc.trans ik) ((paid z (hq hz)).trans ik) vk
      obtain ⟨ak,sp,hb⟩ := ih (Q.erase z) ((erase_subset _ _).trans hq)
        (by rw [card_erase_of_mem hz,hj];omega) A (ik.trans ka) va W
        (fun y hy => by unfold W; exact_mod_cast (hl y (mem_of_mem_erase hy)).1)
      dsimp only
      rw [dispatch]
      dsimp only
      rw [hmin]
      let J := (dispatch N.G vs w D c j (Q.erase z) A).edges
      change K ⊆ J ∧ N.Spans Q J _ ∧ M*J.card+_ ≤ _
      refine ⟨ka.trans ak,⟨sp.1,?_⟩,?_⟩
      · intro y hy
        by_cases e : y = z
        · subst y;exact hg.mono ak
        exact sp.2 y (mem_erase.mpr ⟨e,hy⟩)
      have mono := score_mono N (Subset.refl K) R he (hu z hz)
      change M*A.card+72*N.score K R ε W ≤ M*K.card+72*N.score A R ε W at hpay
      change M*J.card+72*N.score A R ε W ≤ _ at hb
      unfold W at *
      omega
  obtain ⟨_,sp,hb⟩ := aux P.card P Subset.rfl rfl I Subset.rfl vi 0
    (fun z hz => by rw [ok z hz]; exact (action z hz).2.2.1)
  exact ⟨sp,(Nat.le_add_right _ _).trans hb⟩

end LocalError.Finish
