import EpicFail.Unoriented
noncomputable section
namespace EpicFail.Odd
variable {V : Type*} [DecidableEq V] [Fintype V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {h m D q : ℕ}

theorem all_collisions (S : Finset (Record V)) (valid : ∀ p ∈ S, Valid H r B h p)
    {U : Meetings V} (cover : Covers H r B h U) :
    collisions S endpoints ≤ 8*U.card := by
  obtain ⟨A,ha,all⟩ := expand cover
  have mem : ∀ p q, Valid H r B h p → Valid H r B h q → endpoints p = endpoints q →
      p ≠ q → (line p,line q) ∈ A := by
    intro p q hp hq eq ne
    apply all
    exact ⟨fun h => ne (line_inj hp hq h),_,_,_,_,_,_,_,_,hp,hq,
      congrArg Prod.fst eq,congrArg Prod.snd eq,rfl,rfl⟩
  let pairs := fun z => (S.filter fun p => endpoints p = z).offDiag
  have props : ∀ z, ∀ a ∈ pairs z, a.1 ∈ S ∧ a.2 ∈ S ∧ endpoints a.1 = z ∧
      endpoints a.2 = z ∧ a.1 ≠ a.2 := by
    intro z a h
    obtain ⟨h1,h2,ne⟩ := Finset.mem_offDiag.mp h
    obtain ⟨h1,e1⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2,e2⟩ := Finset.mem_filter.mp h2
    exact ⟨h1,h2,e1,e2,ne⟩
  have dis : (↑(Finset.univ : Finset (V × V)) : Set (V × V)).PairwiseDisjoint pairs := by
    intro z _ w _ ne
    exact Finset.disjoint_left.mpr fun a hz hw =>
      ne ((props z a hz).2.2.1.symm.trans (props w a hw).2.2.1)
  have aux : ∀ a ∈ Finset.univ.biUnion pairs, Valid H r B h a.1 ∧ Valid H r B h a.2 ∧
      (line a.1,line a.2) ∈ A := by
    intro a h
    obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp h
    obtain ⟨h1,h2,e1,e2,ne⟩ := props z a hz
    exact ⟨valid _ h1,valid _ h2,mem _ _ (valid _ h1) (valid _ h2) (e1.trans e2.symm) ne⟩
  change (∑ z, (pairs z).card) ≤ _
  rw [← Finset.card_biUnion dis]
  refine (Finset.card_le_card_of_injOn (fun a => (line a.1,line a.2))
    (fun a hu => (aux a hu).2.2) ?_).trans ha
  intro a ha b hb eq
  exact Prod.ext (line_inj (aux a ha).1 (aux b hb).1 (Prod.mk.inj eq).1)
    (line_inj (aux a ha).2.1 (aux b hb).2.1 (Prod.mk.inj eq).2)

theorem numeric_meets {n t z k : ℕ} (hn : 0 < n)
    (low : n*q^k ≤ 2*t) (up : t^2 ≤ n^2*(t+8*z)) :
    q^k ≤ 4*n ∨ q^(2*k) ≤ 64*z := by
  by_cases small : t ≤ 2*n^2
  · left
    apply Nat.le_of_mul_le_mul_left _ hn
    exact low.trans ((Nat.mul_le_mul_left _ small).trans (by apply le_of_eq; ring))
  right
  have large : t^2 ≤ 16*n^2*z := by
    have := Nat.mul_le_mul_right t (le_of_not_ge small)
    linarith only [up,this]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hn 2)
  calc
    n^2*q^(2*k) = (n*q^k)^2 := by rw [mul_pow,← pow_mul,Nat.mul_comm k]
    _ ≤ (2*t)^2 := Nat.pow_le_pow_left low _
    _ = 4*t^2 := by ring
    _ ≤ 4*(16*n^2*z) := Nat.mul_le_mul_left _ large
    _ = _ := by ring

/-- Lemma 4.7 directly in terms of any upper cover of the unordered meets.
For a bound α n² on its size the second case gives q^(2k) ≤ 64 α n². -/
theorem lemma_four_seven (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (bound : ∀ e ∈ H, (partners B e).card ≤ m) (hd : 2*Fintype.card V*D ≤ H.card)
    (cap : 2*m+2+(2*m+2)*h+q ≤ D) (hn : 0 < Fintype.card V)
    {A : Meetings V} (cover : Covers H r B h A) :
    q^(2*h+1) ≤ 4*Fintype.card V ∨ q^(2*(2*h+1)) ≤ 64*A.card := by
  obtain ⟨P,valid,low⟩ := counting simple hi bound hd cap
  have hc : collisions (H.sigma P) endpoints ≤ 8*A.card := by
    apply all_collisions _ _ cover
    intro p hp
    obtain ⟨he,hl⟩ := Finset.mem_sigma.mp hp
    exact valid _ he _ hl
  have up := second_moment (H.sigma P) endpoints
  rw [Fintype.card_prod,← sq] at up
  refine numeric_meets hn ?_ (up.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hc _)))
  rw [← Finset.card_sigma] at low
  rw [pow_succ',← mul_assoc]
  refine (Nat.mul_le_mul_right _ (le_trans ?_ hd)).trans low
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ (show q ≤ D by omega)).trans (by omega)

end EpicFail.Odd
