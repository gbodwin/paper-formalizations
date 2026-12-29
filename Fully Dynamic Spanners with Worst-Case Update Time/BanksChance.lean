import BanksView
namespace DynamicSpanners.Regroup.Link.Cycle
open Buffered Finset
variable {n : ℕ}

theorem recover {G H : Graph (Fin n)} (a : Spanner 5 G H) : Covers 5 G H := by
  classical
  intro u v e
  have h : ∃ i, Walk G u v i := ⟨1,.step e (.nil _)⟩
  have m : dist G u v = some (Nat.find h) := by rw [dist,dite_eq_left h]
  obtain ⟨j,l,d⟩ := a.2 u v _ m
  have lim : Nat.find h ≤ 1 := Nat.find_min' h (.step e (.nil _))
  unfold dist at d
  split at d
  next p =>
    cases Option.some.inj d
    exact ⟨_,by omega,Nat.find_spec p⟩
  next => contradiction

def targetOK (c : Settings) (z : ℕ) (s : Log (Fin n)) (us : Samples n) :=
  let H := chooseLive c.d (bank c us s).fleet
  Spanner 5 s.now H ∧ H.card ≤ z

theorem both {c : Settings} {z : ℕ} {s : Pair (Fin n)} {us : Samples n}
    (a : targetOK c z s.old us) (b : targetOK c z s.new us) :
    Spanner 5 s.graph (joined c us s) ∧ (joined c us s).card ≤ 2*z :=
  ⟨adjacency (sub_union (a.1.1.trans (.of_subset subset_union_left))
    (b.1.1.trans (.of_subset subset_union_right))) (decompose (recover a.1) (recover b.1)),
    (card_union_le ..).trans (by rw [Nat.two_mul];exact Nat.add_le_add a.2 b.2)⟩

def universeOf (n x r : ℕ) := copies (tapes (Fin n) (x*(n+1))) r

def Grant (c : Settings) (E : ℕ → Arc n) (z r p : ℕ) :=
  let U := universeOf n c.x r
  (∀ us ∈ U, Accounted c us E r) ∧
  ∀ i, n^p * (bad U fun us =>
    Spanner 5 (play E i) (visibleAt c us E i) ∧ (visibleAt c us E i).card ≤ 2*z).card ≤ U.card

theorem combine {c : Settings} (hp : 0<c.K) (E : ℕ → Arc n) {z r p : ℕ}
    (bound : ∀ s : Log (Fin n), s.len ≤ 4*n^2 →
      2*n^p * (bad (universeOf n c.x r) (targetOK c z s)).card ≤ (universeOf n c.x r).card) :
    Grant c E z r p := by
  let U := universeOf n c.x r
  refine ⟨fun us m => ?_,?_⟩
  · rw [← copy_count m];exact accounted hp us E
  intro i
  let v := (E 0).1
  let s := logs v E i
  obtain ⟨eq,_,age,_,l,k⟩ := logs_ok v E i
  let R := bad U (targetOK c z s.old)
  let L := bad U (targetOK c z s.new)
  have right : 2*n^p*R.card ≤ U.card := bound _ (by unfold s;omega)
  have left : 2*n^p*L.card ≤ U.card := bound _ (by unfold s;omega)
  have sub : (bad U fun us => Spanner 5 (play E i) (visibleAt c us E i) ∧
      (visibleAt c us E i).card ≤ 2*z) ⊆ R ∪ L := by
    intro us m
    obtain ⟨a,no⟩ := mem_bad_iff.mp m
    by_cases yes : targetOK c z s.old us
    · refine mem_union.mpr (.inr (mem_bad_iff.mpr ⟨a,fun good => no ?_⟩))
      rw [←eq,visibleAt,machine_eq hp us v,(roots_ok hp us _).2.1]
      exact both (s:=s) yes good
    · exact mem_union.mpr (.inl (mem_bad_iff.mpr ⟨a,yes⟩))
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..))).trans
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  rw [←Nat.mul_assoc,Nat.mul_add,Nat.two_mul (universeOf n c.x r).card]
  exact Nat.add_le_add right left

def config (x a h M b P : ℕ) : Settings :=
  ⟨a*(a*h^2),a*h^2,x,reserve b M h,P⟩

theorem unlimited (E : ℕ → Arc n) {x a h M b P r p : ℕ}
    (s : Scale n x a h M)
    (fit : a*(a*h^2)*reserve b M h ≤ n*P) (len : clock (4*n^2) < 2^b)
    (pos : 0 < reserve b M h) (amp : 2*(2*n^p) ≤ 2^r)
    (hit : 2*(2*n^p)*(r*(10*M^2)) ≤ 2^x) :
    Grant (config x a h M b P) E (25*M^2*h^2) r p := by
  apply combine (Nat.mul_pos s.ap (Nat.mul_pos s.ap (Nat.pow_pos s.hp)))
  intro l le
  have z := one l.seq (i:=l.len) (P:=P) (b:=b) (N:=2*n^p) (r:=r)
    (show Scale (Fintype.card (Fin n)) x a h M by simpa)
    (by simpa) (by unfold clock at *;omega) pos amp hit
  rw [Fintype.card_fin] at z
  unfold Good result at z
  rw [graph_eq] at z
  exact z
end DynamicSpanners.Regroup.Link.Cycle
