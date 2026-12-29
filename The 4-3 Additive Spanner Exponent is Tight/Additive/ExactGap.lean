import Additive.Designated
namespace AdditiveLB.Exact
open SimpleGraph Base Classical
noncomputable section
variable {V P : Type} {k : ℕ} (B : Base V P k) (r : P × P) (m : ℕ)

def onPath (z : Outer V) := ∃ i, i ≤ 2*k ∧ z = rho B r i

def height (z : Outer V) :=
  index B r z * radius k + (if onPath B r z then m * index B r z else 0)

theorem canonical (hk : 0 < k) (i : ℕ) (hi : i ≤ 2*k) :
    height B r m (rho B r i) = i * (radius k+m) := by
  have inPath : onPath B r (rho B r i) := ⟨i,hi,rfl⟩
  rw [height,ite_eq_left inPath,index_rho B r hk i hi,Nat.mul_add,Nat.mul_comm m]

theorem inactive (hm : m ≤ 2) (x y : Outer V) (e : (packed B).Adj x y)
    (h : onPath B r y → index B r y ≤ index B r x) :
    height B r m y ≤ height B r m x + radius k := by
  unfold height
  by_cases t : onPath B r y
  · have u := h t
    rw [ite_eq_left t]
    have v := Nat.mul_le_mul_right (radius k) u
    obtain ⟨j,hj,rfl⟩ := t
    have hk : 0 < k := by obtain ⟨a,_⟩ := e; exact Nat.zero_lt_of_lt a.2.2.1.isLt
    have w := Nat.mul_le_mul hm ((index_rho B r hk j hj).le.trans hj)
    unfold radius at *
    omega
  · rw [ite_eq_right t]
    have v := Nat.mul_le_mul_right (radius k) (adjacent B r x y e)
    rw [Nat.succ_mul] at v
    omega

def enter (a : Arc V P k) := height B r m (origin B a) + if marked B r a then m else 1
def leave (a : Arc V P k) := height B r m (dest B a) + if marked B r a then 0 else 1

theorem arc_bound (hm : m ≤ 2) (a : Arc V P k) :
    leave B r m a ≤ enter B r m a + radius k ∧
    enter B r m a ≤ leave B r m a + radius k := by
  unfold enter leave
  by_cases h : marked B r a
  · rw [ite_eq_left h,ite_eq_left h]
    obtain ⟨i,hi,x,y⟩ := h
    have hk := Nat.zero_lt_of_lt a.2.2.1.isLt
    rw [x,y,canonical B r m hk _ hi,canonical B r m hk _ hi.le,Nat.succ_mul]
    omega
  · rw [ite_eq_right h,ite_eq_right h]
    have e : (packed B).Adj (origin B a) (dest B a) := ⟨a,.inl ⟨rfl,rfl⟩⟩
    have f := inactive B r m hm _ _ e (by
      rintro ⟨i,hi,t⟩
      exact le_of_not_gt (fun l ↦ h (into B r a i hi t l)))
    have b := inactive B r m hm _ _ e.symm (by
      rintro ⟨i,hi,t⟩
      exact reverse_into B r a i hi t)
    omega

def phi (x : Node V P k) :=
  min (enter B r m x.1 + x.2.val) (leave B r m x.1 + (radius k - x.2.val))

theorem start (hm : m ≤ 2) (a : Arc V P k) : phi B r m (left a) = enter B r m a := by
  simp [phi,left,min_eq_left (arc_bound B r m hm a).2]

theorem finish (hm : m ≤ 2) (a : Arc V P k) : phi B r m (right a) = leave B r m a := by
  simp [phi,right,min_eq_right (arc_bound B r m hm a).1]

theorem local_step (hm : m ≤ 2) {x y : Node V P k} (l : Link B Set.univ x y)
    (safe : m = 1 ∨ s(x,y) ∉ turns B r) :
    phi B r m y ≤ phi B r m x + 1 ∧ phi B r m x ≤ phi B r m y + 1 := by
  cases l with
  | step x y eq h =>
    unfold phi
    rw [eq]
    omega
  | start a b eq =>
    rw [start B r m hm,start B r m hm]
    unfold enter
    rw [eq]
    split_ifs <;> omega
  | finish a b eq =>
    rw [finish B r m hm,finish B r m hm]
    unfold leave
    rw [eq]
    split_ifs <;> omega
  | turn a b eq _ =>
    rw [start B r m hm,finish B r m hm]
    unfold leave enter
    rw [eq]
    split_ifs with h g
    · have := safe.resolve_right (fun t ↦ t (consecutive B r a b eq g h))
      omega
    all_goals omega

theorem lower (hk : 0 < k) (hm : m ≤ 2) (H : SimpleGraph (Node V P k))
    (sub : H ≤ graph B Set.univ)
    (safe : m = 1 ∨ Disjoint H.edgeSet (turns B r)) :
    ↑(2*k*(radius k+m)-m) ≤ H.edist (src B r hk) (tgt B r hk) := by
  apply lipschitz (phi B r m)
  · intro x y e
    have h : m = 1 ∨ s(x,y) ∉ turns B r :=
      safe.imp_right (fun t ↦ Set.disjoint_left.mp t (H.mem_edgeSet.mpr e))
    rcases (sub e).2 with l|l
    · exact (local_step B r m hm l h).1
    · exact (local_step B r m hm l (by rwa [Sym2.eq_swap])).2
  unfold src tgt
  rw [start B r m hm,finish B r m hm,enter,leave,ite_eq_left (markX B r _),
    ite_eq_left (markY B r _)]
  have x : origin B (X B r ⟨0,hk⟩) = rho B r 0 := rfl
  have y : dest B (Y B r ⟨k-1,by omega⟩) = rho B r (2*k) := by
    simp [dest,Y,rho,show k-1+1=k by omega,show (2*k+1)/2=k by omega]
  rw [x,y,canonical B r m hk _ (Nat.zero_le _),canonical B r m hk _ le_rfl,zero_mul]
  have t := Nat.le_mul_of_pos_left (radius k+m) (by omega : 0 < 2*k)
  omega

/-- Claim 5 as a subgraph test. In particular one may take the edge
support of the short walk as H. -/
theorem claim_five (hk : 0 < k) (H : SimpleGraph (Node V P k))
    (sub : H ≤ graph B Set.univ)
    (short : H.edist (src B r hk) (tgt B r hk) < ↑(cost k+(2*k-1))) :
    ∃ e, e ∈ H.edgeSet ∧ e ∈ turns B r := by
  by_contra! h
  have t := lower B r 2 hk le_rfl H sub (.inr (Set.disjoint_left.mpr h))
  have a := ENat.natCast_lt_natCast.mp (t.trans_lt short)
  unfold cost at a
  simp only [Nat.mul_add,Nat.mul_one] at a
  omega

end
end AdditiveLB.Exact
