import SubsetFT.Slope
namespace SubsetFT.Slope
open Transfer
variable {k i j r a b m : Nat} {u v : V}

theorem advance (hr : r < p k) (q : Walk (damage k r) (w k) (src k) (key k u) m)
    (hu : u ∈ (code k).nodes) (hv : v ∈ (code k).nodes)
    (nu : u ≠ .rail (gate k r)) (nv : v ≠ .rail (gate k r)) (e : Arc k u v) :
    Walk (damage k r) (w k) (src k) (key k v) (m+price k u v) := by
  have g := Code.link (railIn (k:=k) (a:=gate k r) (by unfold gate stop;omega)) hu hv nu nv e
  have eq : w k (key k u) (key k v) = price k u v := by
    simp only [w,key,Code.inverse hu,Code.inverse hv]
  rw [← eq]
  exact .step q g

theorem line (hr : r < p k) (q : Walk (damage k r) (w k) (src k) (key k (.rail a)) m)
    (le : a ≤ b) (lim : b ≤ stop k) (ok : b < gate k r ∨ gate k r < a) :
    Walk (damage k r) (w k) (src k) (key k (.rail b)) (m+(b-a)) := by
  induction b with
  | zero => have : a = 0 := by omega
            subst a;exact q
  | succ b ih =>
    by_cases h : a ≤ b
    · have z := ih h (by omega) (by omega)
      rw [show m+(b+1-a) = m+(b-a)+1 by omega]
      exact advance hr z (railIn (by omega)) (railIn lim) (by simp;omega) (by simp;omega) (.next b)
    have : a = b+1 := by omega
    subst a;simpa using q

theorem path (hi : i < k*k) (hj : j < k) :
    Walk (damage k (slot k i j)) (w k) (src k) (dst k) (total k+dist k j+stop k) := by
  let r := slot k i j
  have hr : r < p k := small hi hj
  have ub : 2*r+2 ≤ stop k := by unfold stop;omega
  have u := line (a:=0) (m:=0) (b:=2*r) hr .nil (by omega) (by omega) (.inl (by unfold gate;omega))
  have mid : ∀ d, d ≤ k → Walk (damage k r) (w k) (src k) (key k (.pt d (i+d*j)))
      (start k r+d*stepCost j) := by
    intro d hd
    induction d with
    | zero =>
      have t := advance hr u (railIn (by omega))
        (v:=.pt 0 i) (by simpa using ptIn hi hj (Nat.zero_le k))
        (by simp [gate]) (by simp) (.take i j hi hj)
      simpa [price,Nat.add_sub_of_le (Nat.le_of_lt (entry hr))] using t
    | succ d ih =>
      have t := advance hr (ih (by omega)) (ptIn hi hj (by omega))
        (ptIn hi hj hd) (by simp) (by simp)
        (by rw [Nat.succ_mul,← Nat.add_assoc];exact .slope _ _ j hj)
      simpa [price,Nat.succ_mul,← Nat.add_assoc] using t
  have endp := advance hr (mid k (by omega)) (ptIn hi hj (by omega))
    (railIn ub) (by simp) (by simp [gate]) (.back i j hi hj)
  have fin := line hr endp ub (Nat.le_refl _) (.inr (by unfold gate;omega))
  simp only [price,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at fin
  rw [← sumCost hr,dist,show start k r+finish k r+k*stepCost j+stop k =
      start k r+k*stepCost j+(finish k r+(2*r+2))+(stop k-(2*r+2)) by omega]
  exact fin

theorem trace {H : Rel (N k)} (sub : Sub H (net k))
    (P : V → Nat → Prop) (base : P (.rail 0) 0)
    (step : ∀ i j m, Arc k i j → H (key k i) (key k j) → i ≠ .rail (gate k r) →
      j ≠ .rail (gate k r) → P i m → P j (m+price k i j))
    (q : Walk (cut H (broken k r)) (w k) (src k) (dst k) b) : P (.rail (stop k)) b := by
  suffices ∀ v d, Walk (cut H (broken k r)) (w k) (src k) v d →
      P ((code k).read v) d by
    simpa only [dst,key,Code.inverse (railIn (Nat.le_refl (stop k)))] using this _ _ q
  intro v d walk
  induction walk with
  | nil => simpa only [src,key,Code.inverse (railIn (Nat.zero_le (stop k)))] using base
  | @step i j m _ e ih =>
    obtain ⟨si,sj,g⟩ := sub e.1
    exact step _ _ m g (by unfold key;rw [si,sj];exact e.1)
      (fun h => e.2.1 (si.symm.trans (congrArg _ h)))
      (fun h => e.2.2 (sj.symm.trans (congrArg _ h))) ih
end SubsetFT.Slope
