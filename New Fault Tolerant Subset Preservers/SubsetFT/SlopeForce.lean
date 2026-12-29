import SubsetFT.SlopePath
namespace SubsetFT.Slope
variable {k i j r a d m : Nat} {H : Rel (N k)}

def straight (H : Rel (N k)) (i j d : Nat) :=
  ∀ h, h < d → H (key k (.pt h (i+h*j))) (key k (.pt (h+1) (i+(h+1)*j)))

def P (k i j d a : Nat) := start k (slot k i j)+d+(j*a+j*a)
def M (i j d m : Nat) := m+(j*i+j*i)+d*(j*j)

def Tally (H : Rel (N k)) (i j : Nat) : V → Nat → Prop
| .rail a, m => a ≤ m ∧ (gate k (slot k i j) < a →
    total k+dist k j+a ≤ m ∧ (total k+dist k j+a = m → straight H i j k))
| .pt d a, m => start k (slot k i j) ≤ m ∧
    (start k (slot k i j)+width k ≤ m ∨
    (P k i j d a ≤ M i j d m ∧ (P k i j d a = M i j d m → a = i+d*j ∧ straight H i j d)))

theorem point {b : Nat} (e : H (key k (.pt d a)) (key k (.pt (d+1) (a+b))))
    (t : Tally H i j (.pt d a) m) : Tally H i j (.pt (d+1) (a+b)) (m+stepCost b) := by
  unfold Tally at *
  refine ⟨Nat.le_trans t.1 (Nat.le_add_right _ _),?_⟩
  rcases t.2 with h|⟨le,eq⟩
  · exact .inl (Nat.le_trans h (Nat.le_add_right _ _))
  right
  unfold P M stepCost
  rw [Nat.mul_add j a b,Nat.succ_mul]
  unfold P M at le eq
  obtain ⟨c,f⟩ := convex b j
  refine ⟨by omega,?_⟩
  intro h
  have := f (by omega)
  obtain ⟨rfl,g⟩ := eq (by omega)
  subst b
  refine ⟨by rw [Nat.succ_mul,Nat.add_assoc],?_⟩
  intro u hu
  by_cases r : u < d
  · exact g _ r
  have : u = d := by omega
  subst u
  rwa [Nat.succ_mul,← Nat.add_assoc]

theorem take {x y : Nat} (hi : i < k*k) (hj : j < k) (hy : y < k)
    (t : Tally H i j (.rail (2*slot k x y)) m) :
    Tally H i j (.pt 0 x) (m+price k (.rail (2*slot k x y)) (.pt 0 x)) := by
  simp only [Tally,price,Nat.mul_div_cancel_left _ (by decide : 0 < 2),gate] at *
  have enough : start k (slot k x y) ≤ m+(start k (slot k x y)-2*slot k x y) := by omega
  by_cases high : start k (slot k i j)+width k ≤ m+(start k (slot k x y)-2*slot k x y)
  · exact ⟨by omega,.inl high⟩
  rcases Nat.lt_trichotomy (slot k x y) (slot k i j) with h|h|h
  · have l := Nat.mul_le_mul_right (width k)
      (show (p k-slot k i j)+1 ≤ p k-slot k x y from by have := small hi hj;omega)
    rw [Nat.succ_mul] at l
    unfold start at enough high;omega
  · obtain ⟨rfl,rfl⟩ := unique hy hj h
    exact ⟨enough,.inr ⟨by simp [P,M];omega,fun _ => ⟨by simp,by intro u hu;omega⟩⟩⟩
  have l := (t.2 (by omega)).1
  have g := sumCost (small hi hj)
  unfold finish at g
  rw [Nat.succ_mul] at g
  omega

theorem endpoint (hj : j < k) (t : Tally H i j (.pt k (i+k*j)) m) :
    start k (slot k i j)+dist k j ≤ m ∧ (start k (slot k i j)+dist k j = m → straight H i j k) := by
  rcases t.2 with h|⟨le,f⟩
  · have := gap hj
    exact ⟨by omega,by intro;omega⟩
  unfold P M at le f
  rw [Nat.mul_add j i,show j*(k*j) = k*(j*j) by ac_rfl] at le f
  unfold dist stepCost
  rw [Nat.mul_add,Nat.mul_one]
  exact ⟨by omega,fun _ => (f (by omega)).2⟩

theorem back {x y : Nat} (hi : i < k*k) (hj : j < k) (hy : y < k)
    (t : Tally H i j (.pt k (x+k*y)) m) :
    Tally H i j (.rail (2*slot k x y+2)) (m+price k (.pt k (x+k*y)) (.rail (2*slot k x y+2))) := by
  simp only [Tally,price,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0 < 2),gate]
  refine ⟨by omega,?_⟩
  intro l
  have g := sumCost (small hi hj)
  by_cases h : slot k i j = slot k x y
  · obtain ⟨rfl,rfl⟩ := unique hj hy h
    obtain ⟨lo,z⟩ := endpoint hj t
    exact ⟨by omega,fun _ => z (by omega)⟩
  have inc : finish k (slot k i j)+width k ≤ finish k (slot k x y) := by
    unfold finish
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have := gap hj
  have base := t.1
  exact ⟨by omega,by intro;omega⟩

theorem forced (hi : i < k*k) (hj : j < k)
    (pr : Preserves (net k) H (w k) (onePair (src k) (dst k)) (single true true)) :
    straight H i j k := by
  obtain ⟨b,q,le⟩ := (pr.2 (broken k (slot k i j)) rfl _ _ ⟨rfl,rfl⟩ _).mp
    ⟨_,path hi hj,Nat.le_refl _⟩
  have z : Tally H i j (.rail (stop k)) b := by
    apply trace pr.1 _ _ _ q
    · simp [Tally]
    intro u v m edge e nu _ t
    cases edge with
    | next a =>
      have ne : a ≠ gate k (slot k i j) := fun r => nu (congrArg V.rail r)
      simp only [Tally,price] at *
      refine ⟨by omega,fun l => ?_⟩
      obtain ⟨lo,z⟩ := t.2 (by omega)
      exact ⟨by omega,fun _ => z (by omega)⟩
    | take _ _ _ hy => exact take hi hj hy t
    | back _ _ _ hy => exact back hi hj hy t
    | slope => simp only [price,Nat.add_sub_cancel_left];exact point e t
  obtain ⟨lo,f⟩ := z.2 (by unfold gate stop;have := small hi hj;omega)
  exact f (Nat.le_antisymm lo le)
end SubsetFT.Slope
