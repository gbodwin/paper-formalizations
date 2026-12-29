import Ties.Algorithm
namespace VeryFaulty.Source.Tie
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {R : Rel V} {S : Finset V}
  {sym : Bool} {k f L D : ℕ} (π : Rule V)

/-- The selected path in the surviving input traverses only surviving
output arcs. The intersection is taken before constructing a path. -/
def Retains (R : Rel V) (sym : Bool) (S : Finset V) (f : ℕ) (H : Edges V) : Prop :=
  ∀ ⦃s⦄, s ∈ S → ∀ F : Edges V, F.card ≤ f → ∀ ⦃t d⦄,
    Best (alive R sym F) s t d →
    Path (both (π.pick (alive R sym F) t) (alive (arcs sym H) sym F)) s t d

theorem full (E : V → Finset V) (ends : ∀ t, Endings π R sym S t (E t) f) :
    Retains π R sym S f (pack R E) := by
  classical
  intro s hs F hf t d p
  induction d generalizing t with
  | zero => cases p.1; exact .nil _
  | succ d ih =>
    obtain ⟨u,hu,q,e⟩ := ends t hs F hf p
    have old := π.sub e
    have r : Best (alive R sym F) s u d :=
      ⟨q.mono (fun _ _ h => π.sub h),fun _ m => Nat.le_of_succ_le_succ (p.2 (m.append old))⟩
    have pre := π.initial (a := d) (b := 1) p q (.step e (.nil _))
    have align := synchronize (π.single _ u) (fun _ _ h => h.2) (fun _ _ h => h.1) pre (ih r)
    have mem : (u,t) ∈ pack R E := mem_filter.mpr ⟨mem_biUnion.mpr ⟨t,mem_univ _,
      mem_image.mpr ⟨u,hu,rfl⟩⟩,old.1⟩
    exact (align.2.mono (fun _ _ h => ⟨h.1.1,h.2.2⟩)).append ⟨e,.inl mem,old.2⟩

noncomputable def run (R : Rel V) (sym : Bool) (S : Finset V) (f L k : ℕ)
    (z : (tape V L k f).Ω) : Edges V := by
  classical
  exact if 2 ≤ L then pack R (fun t => runTarget π sym t L k f R S z)
    else univ.filter fun e => R e.1 e.2

theorem run_scaled (R : Rel V) (sym : Bool) (S : Finset V) (f : ℕ) (valid : Valid sym R)
    (hl : 0 < L) (hn : L^(2^f) ≤ Fintype.card V)
    (hs : S.card*L^(2^f) ≤ 8*Fintype.card V*k)
    (hk : D * Fintype.card (Scenario V f) ≤ 2^k) (hk' : 0 < k) (hd : 0 < D) :
    Chance D (Fintype.card V*f) (fun z => let H := run π R sym S f L k z
      Sourcewise R sym S f H ∧ Retains π R sym S f H ∧
        (2 ≤ L → ∀ t, AllRounds π sym t L k f R S z) ∧ H.card*L ≤ 16*Fintype.card V^2*k) := by
  classical
  let n := Fintype.card V
  by_cases h : 2 ≤ L
  · have hh := Chance.union hd _ (fun t => run_correct π R sym S t f hk hk' hd h hn hs)
    apply hh.mono
    intro z hz
    let E := fun t => runTarget π sym t L k f R S z
    have he (t) : (E t).card ≤ 16*n*k/L :=
      (Nat.le_div_iff_mul_le hl).mpr ((Nat.mul_le_mul_right_iff
        (Nat.pow_pos hl : 0 < L^(2^f))).mp ((Nat.le_add_right _ _).trans (hz t).1))
    have en : ∀ t, Endings π R sym S t (E t) f := fun t => head π (hz t).2
    obtain ⟨sw,hc⟩ := pack_spec R sym S f valid E (fun t => weaker π (en t)) _ he
    simp only [run,ite_eq_left h]
    refine ⟨sw,full π E en,fun _ t => (hz t).2,?_⟩
    calc
      _ ≤ n*(16*n*k/L)*L := Nat.mul_le_mul_right _ hc
      _ ≤ n*(16*n*k) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = _ := by unfold n; ring
  apply Chance.sure
  intro z
  simp only [run,ite_eq_right h]
  refine ⟨⟨?_,?_⟩,?_,fun eq => (h eq).elim,?_⟩
  · rintro a b (he|⟨h',he⟩)
    · exact (mem_filter.mp he).2
    · exact valid h' (mem_filter.mp he).2
  · intro s _ F _ t d p
    exact p.1.mono fun _ _ he => ⟨.inl (mem_filter.mpr ⟨mem_univ _,he.1⟩),he.2⟩
  · intro s _ F _ t d p
    exact (π.realize p).mono fun _ _ e => ⟨e,.inl (mem_filter.mpr ⟨mem_univ _,(π.sub e).1⟩),(π.sub e).2⟩
  · have he : L = 1 := by omega
    rw [he,mul_one]
    apply (card_filter_le _ _).trans
    rw [card_univ,Fintype.card_prod,pow_two]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans (Nat.le_mul_of_pos_right _ hk')

theorem randomized21 (R : Rel V) (sym : Bool) (S : Finset V) (f c : ℕ) (valid : Valid sym R)
    (hS : 0 < S.card) :
    ∃ L, 0 < L ∧ WHP (Fintype.card V) c (fun z =>
      let k := trials (Fintype.card V) f c
      let H := run π R sym S f L k z
      Sourcewise R sym S f H ∧ Retains π R sym S f H ∧
        (2 ≤ L → ∀ t, AllRounds π sym t L k f R S z) ∧ H.card^(2^f) ≤
        S.card * (32*Fintype.card V*k)^(2^f) * Fintype.card V^(2^f-1)) := by
  let n := Fintype.card V
  let k := trials n f c
  let q := 2^f
  have hn : 0 < n := hS.trans_le (card_le_univ _)
  have hq : 0 < q := by unfold q; positivity
  have hk : 0 < k := lt_of_lt_of_le (Nat.succ_pos _) (trials_ge n f c)
  obtain ⟨L,hl,hs,hu⟩ := scale_parameter hS (card_le_univ _) hq
  have hlq : L^q ≤ n := (Nat.le_mul_of_pos_left _ hS).trans hs
  have hs' : S.card*L^q ≤ 8*n*k := hs.trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans (Nat.le_mul_of_pos_right _ hk))
  have ok := run_scaled π R sym S f valid hl hlq hs' (budget_ok c hn) hk (Nat.succ_pos _)
  refine ⟨L,hl,high (ok.mono ?_) (Nat.le_succ _) (tape_pos hn)⟩
  intro z hz
  let H := run π R sym S f L k z
  have hc : H.card*L ≤ 16*n^2*k := hz.2.2.2
  refine ⟨hz.1,hz.2.1,hz.2.2.1,(Nat.mul_le_mul_right_iff hn).mp ?_⟩
  change H.card^q*n ≤ S.card*(32*n*k)^q*n^(q-1)*n
  calc
    _ ≤ H.card^q*(S.card*(2*L)^q) := Nat.mul_le_mul_left _ hu
    _ = S.card*(2*(H.card*L))^q := by rw [show 2*(H.card*L)=H.card*(2*L) by ring,mul_pow]; ring
    _ ≤ S.card*((32*n*k)*n)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      ((Nat.mul_le_mul_left 2 hc).trans (by apply le_of_eq; ring)) _)
    _ = _ := by rw [mul_pow,Nat.mul_assoc _ (n^(q-1)),← pow_succ,Nat.sub_add_cancel hq]; ring

end VeryFaulty.Source.Tie
