import Choosing
set_option autoImplicit false
namespace Bridge.Clean
variable {P V : Type} {E : Edge P V} {s : Rows P V} {ps : List P} {vs : List V}
  {n p k T L g A a b h : Nat}

theorem conflictAtCut (u v : P × V) (le : g ≤ k) :
    conflict E k g u v ↔ u.1 = v.1 ∧ E u.1 v.2 u.2 ∧ Back E g u.1 u.2 v.2 := by
  refine ⟨fun c => ⟨c.1,c.2.1,?_⟩,fun c => ⟨c.1,c.2.1,.inl c.2.2⟩⟩
  exact c.2.2.resolve_right (by rintro ⟨d,_,_,_⟩; omega)

theorem Data.safeMass (d : Data E s ps vs) (free : Free E All k)
    (safe : NoBypass E g) (hk : 2 ≤ k)
    (vn : vs.length ≤ n) (rp : ps.length ≤ p)
    (cap : Preserver n p a b A) (width : 0 < L)
    (short : a*L < b*g) (room : s.length ≤ 4*(p*L)) :
    s.length ≤ 5*A+p := by
  have fit : ps.length*L+s.length ≤ 5*p*L := by
    have le := Nat.mul_le_mul_right L rp
    rw [Nat.mul_assoc 5]; omega
  have hi := d.protectedUpper (o := false) rfl free hk vn cap width short fit
  exact Nat.le_trans (d.guardCount safe L) (Nat.add_le_add hi rp)

/-- Loss is charged to the number of distinct return endpoints per
incidence, without any dependence on the number of routes per pair. -/
theorem Data.charge (d : Data E s ps vs) (free : Free E All k) (hk : 2 ≤ k)
    (vn : vs.length ≤ n) (rp : ps.length ≤ p)
    (cap : Preserver n p a b A) (width : 0 < L)
    (short : a*L < b*g) (room : s.length ≤ 4*(p*L)) (h : Nat) :
    s.length ≤ h*(5*A+p) + hot E s k g h := by
  obtain ⟨K,safe,bound⟩ := d.chooseSafe free g h
  have le : (retained s K).length ≤ s.length := sub.length_le
  have keep := (d.filtered K).safeMass (free.restrictTo K) safe hk vn rp cap
    width short (Nat.le_trans le room)
  exact Nat.le_trans bound (Nat.add_le_add_right (Nat.mul_le_mul_left h keep) _)

theorem Data.fullCharge (d : Data E s ps vs) (free : Free E All k)
    (hk : 2 ≤ k) (hn : 2 ≤ n) (hp : 0 < p) (np : p ≤ n*n)
    (vn : vs.length ≤ n) (rp : ps.length ≤ p) (size : s.length ≤ T)
    (cap : Preserver n p a b A)
    (enough : a*span T p 1 < b*g) (ph : 0 < h) :
    s.length ≤ 18*h*A + hot E s k g h := by
  have base := cap.baseline hn np
  have bound : 18*A ≤ 18*h*A := Nat.mul_le_mul_right A (Nat.le_mul_of_pos_right _ ph)
  by_cases high : 2*p < T
  · obtain ⟨width,_,space⟩ := scales hp (show 0 < 1 by decide) (show 0 < 1 by decide)
      (T := T) (by omega) (show 1 ≤ 1*1 by decide)
    have z := d.charge free hk vn rp cap width enough (Nat.le_trans size space) h
    have u := Nat.mul_le_mul_left h (show 5*A+p ≤ 18*A by omega)
    rw [Nat.mul_left_comm h 18,← Nat.mul_assoc] at u
    omega
  omega

/-- Exact target stretch. At this depth every conflict comes from a
backwards route with pairwise distinct nonriver labels. -/
theorem charge50 (d : Data E s ps vs) (free : Free E All k)
    (hk : 2 ≤ k) (hn : 2 ≤ n) (hp : 0 < p) (np : p ≤ n*n)
    (vn : vs.length ≤ n) (rp : ps.length ≤ p) (size : s.length = T)
    (cap : Preserver n p (2*p*k) T A) (ph : 0 < h) (pt : 0 < T) :
    T ≤ 18*h*A + hot E s k k h := by
  have low : 2*p*span T p 1 ≤ T-1 := by
    unfold span; rw [Nat.mul_one]; exact Nat.mul_div_le _ _
  have short := Nat.mul_lt_mul_of_pos_right
    (show 2*p*span T p 1 < T by omega) (show 0 < k by omega)
  rw [Nat.mul_right_comm] at short
  exact size ▸ d.fullCharge free hk hn hp np vn rp (Nat.le_of_eq size) cap short ph

theorem sparse50 (d : Data E s ps vs) (free : Free E All k)
    (hk : 2 ≤ k) (hn : 2 ≤ n) (hp : 0 < p) (np : p ≤ n*n)
    (vn : vs.length ≤ n) (rp : ps.length ≤ p) (size : s.length = T)
    (cap : Preserver n p (2*p*k) T A) (ph : 0 < h) (pt : 0 < T)
    (sparse : 2*(pairs E s k k).length ≤ T*h) : T ≤ 36*h*A := by
  have z := charge50 d free hk hn hp np vn rp size cap ph pt
  have many := hotBound d.nd E k k h
  have few : 2*hot E s k k h ≤ T := by
    apply Nat.le_of_mul_le_mul_right _ ph
    rw [Nat.mul_assoc]; omega
  rw [show 36=2*18 by rfl,Nat.mul_assoc 2 18,Nat.mul_assoc 2 (18*h)]
  omega

end Bridge.Clean
