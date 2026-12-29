import Grid
noncomputable section
set_option autoImplicit false
namespace BBW.Grid
variable {L : ℕ} {x y z : V L} {i j k l : Ix L} {α β : ℝ}

def atIx (L t : ℕ) : Ix L := ⟨min t L,by omega⟩
theorem index (i : Ix L) : atIx L i.val = i :=
  Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))

def row (h : Weight (V L)) (i : Ix L) : ℕ → ℝ
 | 0 => 0
 | n+1 => row h i n + h (i,atIx L n) (i,atIx L (n+1))
def column (h : Weight (V L)) (j : Ix L) : ℕ → ℝ
 | 0 => 0
 | n+1 => column h j n + h (atIx L (n+1),j) (atIx L n,j)

variable (h : Weight (V L))
theorem row_step (i : Ix L) (e : l.val = j.val+1) :
    row h i l.val = row h i j.val + h (i,j) (i,l) := by
  rw [e,row,← e,index,index]
theorem col_step (j : Ix L) (e : i.val = k.val+1) :
    column h j i.val = column h j k.val + h (i,j) (k,j) := by
  rw [e,column,← e,index,index]

theorem fastH (p : Walk E x y) (f : Fast p) :
    p.cost h = column h x.2 x.1.val - column h x.2 y.1.val +
      (row h y.1 y.2.val - row h y.1 x.2.val) := by
  induction p with
  | nil => simp [Walk.cost]
  | @cons a b c e q ih =>
    rw [Walk.cost,ih f.2]
    rcases fast_first f with ⟨he,hk,_⟩|⟨hk,he,ht⟩
    · rw [col_step h a.2 he,hk]
      have hb : (a.1,b.2) = a := by rw [← hk]
      rw [hb]
      simp only [Prod.mk.eta]
      ring
    · rw [← ht,← hk, row_step h a.1 he]
      have hb : (a.1,b.2) = b := by rw [hk]
      rw [hb]
      simp only [Prod.mk.eta]
      ring

theorem appCost (p : Walk E x y) (q : Walk E y z) :
    (p.append q).cost h = p.cost h + q.cost h := by
  induction p with
  | nil => simp [Walk.append,Walk.cost]
  | cons _ _ ih => rw [Walk.append,Walk.cost,ih,Walk.cost,add_assoc]

theorem alternate (hi : k.val < i.val) (hj : j.val < l.val) :
    ∃ q : Path E (i,j) (k,l), ¬ Fast q.val ∧
      q.val.cost h = row h i l.val - row h i j.val +
        (column h l i.val - column h l k.val) := by
  obtain ⟨a,ha⟩ := route (i,j) (i,l) le_rfl hj.le
  obtain ⟨b,hb⟩ := route (i,l) (k,l) hi.le le_rfl
  refine ⟨⟨a.append b,(a.append b).simple dag⟩,?_,?_⟩
  · obtain ⟨u,e,r,rfl⟩ := a.start (by
      intro eq; have he := (Prod.mk.inj eq).2; rw [he] at hj; omega)
    have hu : i = u.1 := by
      rcases e with ⟨v,_⟩|⟨v,_⟩
      · have ht : i.val ≤ u.1.val := (mono r).1
        change i.val = u.1.val+1 at v; omega
      · exact v
    intro f
    have hh : i = k := f.1 hu
    rw [hh] at hi; omega
  · change (a.append b).cost h = _
    rw [appCost,fastH h a ha,fastH h b hb]
    simp

variable {h}
theorem strict (hp : Positive E h) (ha : 1 < α) (hb : 1 < β)
    (pres : TwoSided E (g α) h β α) (p q : Path E x y)
    (fp : Fast p.val) (fq : ¬ Fast q.val) :
    β * p.val.cost h < q.val.cost h := by
  have keep : OneSided E (g α) h α := by
    intro a b r hr t
    exact pres r (fun s => (hr s).trans
        (le_mul_of_one_le_left (s.val.nonneg hp) hb.le)) t
  have u := canonical ha p fp
  have sh := u.keep keep
  by_contra! bad
  have aq : Approx β h q := (approx_iff_distance (by linarith) q p sh).mpr bad
  have eq := u.2 q (pres q aq)
  exact fq (eq ▸ fp)

theorem compare (hp : Positive E h) (ha : 1 < α) (hb : 1 < β)
    (pres : TwoSided E (g α) h β α) (hi : k.val < i.val) (hj : j.val < l.val) :
    β * (column h j i.val - column h j k.val + (row h k l.val - row h k j.val)) <
      row h i l.val - row h i j.val + (column h l i.val - column h l k.val) := by
  obtain ⟨p,f,_⟩ := both (x := (i,j)) (y := (k,l)) ha hi.le hj.le
  obtain ⟨q,bad,cost⟩ := alternate h hi hj
  have hlt := strict hp ha hb pres p q f bad
  rw [cost,fastH h p.val f] at hlt
  exact hlt

end BBW.Grid
