import OnlineReachabilityPreservers.StripScale

/-! Compare indexed half maxima at changing path budgets. A missing
box forces near doubling even if the number of paths has fallen. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Falling
open Finset
variable {k n p q u r : ℕ}

noncomputable def peak (k n p : ℕ) :=
  if h : 0 < n ∧ 0 < p then
    ∑ i, ((localOrderExtremal_isDense n p k true h.1 h.2).choose i).length
  else 0

theorem attain (k : ℕ) (hn : 0 < n) (hp : 0 < p) :
    ∃ paths : Fin p → List (Fin n), (∀ i, (paths i).Nodup) ∧
      localOrderAdmissible true k paths ∧ (∑ i, (paths i).length) = peak k n p ∧
      Profile.Bound true k n p (peak k n p) ∧ n ≤ peak k n p ∧ p ≤ peak k n p := by
  have spec := (localOrderExtremal_isDense n p k true hn hp).choose_spec
  rw [peak]; split
  case isFalse bad => exact (bad ⟨hn,hp⟩).elim
  exact ⟨_,spec.1,spec.2.1,rfl,spec.2.2⟩

theorem shrink (k : ℕ) (hn : 0 < n) (hu : 0 < u) (hq : 0 < q) (step : u ≤ 2^r*q) :
    peak k n u ≤ 2^r*peak k (2*n) q := by
  obtain ⟨rows,nd,ok,eq,_⟩ := attain k hn hu
  obtain ⟨_,_,_,_,top,_⟩ := attain k (show 0 < 2*n by omega) hq
  have b := scaled_rectangle_mass_bound (by decide : 0 < 1) (by positivity : 0 < 2^r)
    top (by omega) step rows nd ok
  rwa [eq,mul_one] at b

theorem jump (lo : 6 ≤ k) (hi : k ≤ 8) (hn : 0 < n) (hu : 0 < u) (hq : 0 < q)
    (left : 2*max u q ≤ p) (right : p ≤ 145*q) (room : 16*p ≤ (2*n)^2)
    (miss : ¬ Strip.Box k (2*n) p) :
    144*peak k n u ≤ 73*peak k (2*n) q := by
  have big : 0 < 2*n := by omega
  obtain ⟨rows,nd,ok,eq,top,d,h⟩ := attain k big (show 0 < p by omega)
  rw [← eq] at top d h
  have axis := (Profile.axis rows nd ok (big.trans_le d) top lo hi
    (by decide : 0 < 145)).resolve_left fun good =>
      miss (Strip.box lo big (by omega) room (Nat.le_add_left _ _) d h top good)
  obtain ⟨large,s,f,low⟩ := (axis (2*n) le_rfl q (by omega) right (by omega)).1
  obtain ⟨_,_,_,_,bound,_⟩ := attain k big hq
  have upper := (axis n (by omega) (max u q) (by omega) (by omega) (by omega)).2
  obtain ⟨small,ss,legal,mass,_⟩ := attain k hn hu
  have prev : Profile.Bound true k n (max u q) (peak k n (max u q)) :=
    (attain k hn (show 0 < max u q by omega)).choose_spec.2.2.2.1
  have le := scaled_rectangle_mass_bound (by decide : 0 < 1) (by decide : 0 < 1)
    prev (by omega) (by omega) small ss legal
  obtain ⟨mid,ms,mf,me,_⟩ := attain k hn (show 0 < max u q by omega)
  specialize upper mid ms mf
  rw [me,show 2*n-n=n by omega] at upper
  rw [mass,one_mul,one_mul] at le
  have topLarge := bound large s f
  apply Nat.le_of_mul_le_mul_left _ hn
  nlinarith only [low,upper,Nat.mul_le_mul_left n topLarge,Nat.mul_le_mul_left n le]

end OnlineReachabilityPreservers.Falling
