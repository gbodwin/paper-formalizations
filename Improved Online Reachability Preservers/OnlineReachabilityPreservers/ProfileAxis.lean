import OnlineReachabilityPreservers.ProfileRows

/-! Through half cutoff eight, a failure forces the intermediate
maximum to depend almost entirely on the vertex fraction. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Profile
open Finset
variable {n p N P t M k : ℕ} {half : Bool}

theorem reserve (paths : Fin P → List (Fin N))
    (ss : ∀ a, (paths a).Nodup) (ok : localOrderAdmissible half k paths)
    (R : Finset (Fin P × Fin N)) (sub : R ⊆ pieceIncidences paths univ)
    (rare : t*(R.image Prod.fst).card ≤ P) (large : t*M ≤ t*R.card+M)
    (pt : 0 < t) (nx : n ≤ N) (room : P ≤ t*p) :
    ∃ out : Fin p → List (Fin n), (∀ a, (out a).Nodup) ∧
      localOrderAdmissible half k out ∧
      n*(t*M) ≤ N*t*(∑ a, (out a).length)+n*M := by
  obtain ⟨T,ts,count,mass⟩ := Joint.trim R Prod.snd nx (u:=n) (by
    rw [mul_comm n]
    exact Nat.mul_le_mul_right _ (by simpa using card_le_univ (R.image Prod.snd)))
  have fit : (T.image Prod.fst).card ≤ p := (card_le_card
    (image_mono Prod.fst ts)).trans (Nat.le_of_mul_le_mul_left (rare.trans room) pt)
  obtain ⟨part,nd,legal,card⟩ := power_restrict_incidences paths ss ok T (ts.trans sub)
  obtain ⟨out,so,lo,total⟩ := exists_disjoint_copies_with_budgets (t := 1) part nd legal
    (by simpa using count : 1*(T.image Prod.snd).card ≤ n)
    (by simpa using fit : 1*(T.image Prod.fst).card ≤ p)
  refine ⟨out,so,lo,?_⟩
  rw [total,one_mul,card]
  calc
    _ ≤ n*(t*R.card+M) := Nat.mul_le_mul_left _ large
    _ = t*(n*R.card)+n*M := by ring
    _ ≤ t*(N*T.card)+n*M := Nat.add_le_add_right (Nat.mul_le_mul_left t mass) _
    _ = _ := by ring

def Axis (k N P M t : ℕ) : Prop :=
  ∀ n ≤ N, ∀ p ≤ P, P ≤ t*p → P ≤ t*(P-p) →
    (∃ out : Fin p → List (Fin n), (∀ a, (out a).Nodup) ∧
      localOrderAdmissible true k out ∧
      n*(t*M) ≤ N*t*(∑ a, (out a).length)+n*M) ∧
    (∀ out : Fin p → List (Fin n), (∀ a, (out a).Nodup) →
      localOrderAdmissible true k out →
      N*t*(∑ a, (out a).length) ≤ n*(t*M)+(N-n)*M)

theorem axis (paths : Fin P → List (Fin N))
    (ss : ∀ a, (paths a).Nodup) (ok : localOrderAdmissible true k paths)
    (pos : 0 < ∑ a, (paths a).length)
    (top : Bound true k N P (∑ a, (paths a).length))
    (lo : 6 ≤ k) (hi : k ≤ 8) (pt : 0 < t) :
    let M := ∑ a, (paths a).length
    RowBand.Clean N P k M (t*RowBand.loss k (t*t)) ∨ Axis k N P M t := by
  intro M
  rcases rows_or_clean paths ss ok pos lo hi t with h | other
  · exact .inl h
  obtain ⟨R,sub,rare,large⟩ := other
  right
  intro n nx p px l r
  refine ⟨reserve paths ss ok R sub rare large pt nx l,?_⟩
  intro out nd legal
  obtain ⟨rest,ns,free,mass⟩ := reserve paths ss ok R sub rare large pt (Nat.sub_le N n) r
  have whole : Bound true k (n+(N-n)) (p+(P-p)) M := by
    rw [Nat.add_sub_of_le nx,Nat.add_sub_of_le px]
    exact top
  have cap := Nat.mul_le_mul_left (N*t) (complementary whole out rest nd ns legal free)
  have eq : N*t*M = n*(t*M)+(N-n)*(t*M) := by
    rw [← add_mul,Nat.add_sub_of_le nx,mul_assoc]
  rw [mul_add,eq] at cap
  change (N-n)*(t*M) ≤ _ + (N-n)*M at mass
  omega

end OnlineReachabilityPreservers.Profile
