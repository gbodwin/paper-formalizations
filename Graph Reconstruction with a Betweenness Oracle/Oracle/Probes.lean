import Oracle.Centers

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V : Type} {A B : Finset V} {G : SimpleGraph V} {j s : ℕ}

def probes (h : B.Nonempty) : ℕ → Program V (List V) 0
  | 0 => .ret []
  | m+1 => .draw B h fun x => (probes h m).map (List.cons x)

theorem probes_mono (h : B.Nonempty) (m : ℕ) {f g : List V → ℚ}
    (i : ∀ Y, Y.length = m → f Y ≤ g Y) :
    (probes h m).E G f ≤ (probes h m).E G g := by
  induction m generalizing f g with
  | zero => exact i [] rfl
  | succ m ih =>
    simp only [probes,Program.E,Program.mapE]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro x _
    exact ih fun Y c => i _ (by simp [c])

def hits (G : SimpleGraph V) (A : Finset V) (w : V) : List V → ℕ
  | [] => 0
  | x :: xs => (if Closer G A w x then 1 else 0) + hits G A w xs

def live (G : SimpleGraph V) (A B : Finset V) (W : List V) (j : ℕ) :=
  B.filter (fun w => j ≤ hits G A w W)

theorem hit_sum (G : SimpleGraph V) (A B : Finset V) (z : V) :
    (∑ w ∈ B, if Closer G A w z then (1:ℚ) else 0) = (better B A G z).card := by
  exact sum_boole (fun w => Closer G A w z) B

theorem hits_mean (h : B.Nonempty) (G : SimpleGraph V) (A : Finset V) (W : List V) (s : ℕ) :
    (draws h (8*s)).E G (fun Y => ∑ w ∈ B, (hits G (A ∪ Y) w W:ℚ)) ≤
      W.length * (B.card / ((8:ℚ)*s+1)) := by
  induction W with
  | nil => simp [hits]
  | cons z W ih =>
    have e (Y : Finset V) :
        (∑ w ∈ B, (hits G (A ∪ Y) w (z::W):ℚ)) =
        ((better B (A ∪ Y) G z).card:ℚ) + ∑ w ∈ B, (hits G (A ∪ Y) w W:ℚ) := by
      simp only [hits,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_add_distrib,hit_sum]
    simp_rw [e,Program.addE]
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_comm (W.length:ℚ),add_mul,one_mul]
    apply add_le_add _ ih
    have q := fewer h (8*s) G z
    push_cast at q
    apply le_trans _ q
    apply Program.mono
    intro Y
    apply Nat.cast_le.mpr
    apply card_le_card
    intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).1,fun b hb => (mem_filter.mp hw).2 b (mem_union_right _ hb)⟩

theorem live_small (h : B.Nonempty) (G : SimpleGraph V) (A : Finset V) (W : List V)
    (pj : 0 < j) (len : W.length = 4*s*j) :
    (draws h (8*s)).E G (fun Y => ((live G (A ∪ Y) B W j).card:ℚ)) ≤ B.card/2 := by
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < j by exact_mod_cast pj)
  rw [← Program.scale]
  apply le_trans _ ((hits_mean h G A W s).trans _)
  · apply Program.mono
    intro Y
    let L := live G (A ∪ Y) B W j
    have a : ∑ _ ∈ L, j ≤ ∑ w ∈ B, hits G (A ∪ Y) w W := by
      apply le_trans (sum_le_sum (g := fun w => hits G (A ∪ Y) w W) (fun w hw => (mem_filter.mp hw).2))
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
    rw [sum_const,smul_eq_mul,mul_comm] at a
    exact_mod_cast a
  · rw [len]
    push_cast
    field_simp
    nlinarith [show 0 ≤ (j:ℚ)*B.card by positivity]

variable [Fintype V]

theorem hits_mgf (h : (univ : Finset V).Nonempty) (w : V) (A : Finset V)
    (G : SimpleGraph V) (m : ℕ) :
    (probes h m).E G (fun W => δ (hits G A w W)) =
      (1 - (cluster G A w).card/(2*(Fintype.card V:ℚ)))^m := by
  induction m with
  | zero => simp [probes,Program.E,hits,δ]
  | succ m ih =>
    let q := 1 - (cluster G A w).card/(2*(Fintype.card V:ℚ))
    have e (z : V) : ((probes h m).map (List.cons z)).E G (fun W => δ (hits G A w W)) =
        q^m + (if Closer G A w z then (-q^m/2) else 0) := by
      rw [Program.mapE]
      by_cases c : Closer G A w z
      · simp only [hits,ite_eq_left c,δ,pow_add,pow_one,Program.scale]
        change (1/2:ℚ) * (probes h m).E G (fun W => δ (hits G A w W)) = _
        rw [ih]; unfold q; ring
      · simp only [hits,ite_eq_right c,zero_add,add_zero]; exact ih
    rw [probes,Program.E]
    simp_rw [e]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul,card_univ]
    have p : (0:ℚ) < Fintype.card V := by have c := card_pos.mpr h; rw [card_univ] at c; exact_mod_cast c
    change ((Fintype.card V:ℚ)*q^m + (cluster G A w).card * (-q^m/2)) / Fintype.card V = q^(m+1)
    rw [pow_succ]
    unfold q
    field_simp
    ring

theorem missed_heavy (h : (univ : Finset V).Nonempty) (w : V) (j : ℕ)
    (big : Fintype.card V < s*(cluster G A w).card) :
    (probes h (4*s*j)).E G (fun W => bit (hits G A w W < j)) ≤ δ j := by
  have p : (0:ℚ) < Fintype.card V := by
    have c := card_pos.mpr h; rw [card_univ] at c; exact_mod_cast c
  let x := 1 - (cluster G A w).card/(2*(Fintype.card V:ℚ))
  have hi : x ≤ 1 := sub_le_self _ (by positivity)
  have lo : 0 ≤ x := by
    have a : ((cluster G A w).card:ℚ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
    unfold x; field_simp; linarith
  have b : 1 ≤ ((2*s:ℕ):ℚ)*(1-x) := by
    have a : (Fintype.card V:ℚ) < s*((cluster G A w).card:ℚ) := by exact_mod_cast big
    unfold x; push_cast; field_simp; linarith
  apply le_of_mul_le_mul_left _ (δpos j)
  rw [← Program.scale]
  apply le_trans _ ((hits_mgf h w A G (4*s*j)).le.trans _)
  · apply Program.mono
    intro W
    by_cases a : hits G A w W < j
    · simp only [bit,ite_eq_left a,mul_one,δ,one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) a.le)
    · simpa [bit,a] using (δpos (hits G A w W)).le
  · change x^(4*s*j) ≤ δ j * δ j
    rw [show 4*s*j = 2*s*(j+j) by ring,pow_mul,δ,← pow_add]
    exact pow_le_pow_left₀ (by positivity) (half_block x lo hi (2*s) b) _

theorem safe_many (h : (univ : Finset V).Nonempty) (ok : Safe G s A B) (Y : Finset V) (j : ℕ) :
    (probes h (4*s*j)).E G (fun W => bit (¬Safe G s (A ∪ Y) (live G (A ∪ Y) B W j))) ≤
      (Fintype.card V:ℚ)*δ j := by
  let F (w : V) (W : List V) := bit (Fintype.card V < s*(cluster G (A ∪ Y) w).card ∧
    hits G (A ∪ Y) w W < j)
  apply le_trans (b := (probes h (4*s*j)).E G (fun W => ∑ w, F w W))
  · apply Program.mono
    intro W
    have p (w) (_ : w ∈ (univ : Finset V)) : 0 ≤ F w W := bit₀ _
    by_cases e : Safe G s (A ∪ Y) (live G (A ∪ Y) B W j)
    · simpa [bit,e] using sum_nonneg p
    unfold Safe at e
    push Not at e
    obtain ⟨w,out,big⟩ := e
    have wb : w ∈ B := by
      by_contra n
      have sub : cluster G (A ∪ Y) w ⊆ cluster G A w := by
        intro z hz
        exact mem_filter.mpr ⟨mem_univ _,fun a ha => (mem_filter.mp hz).2 a (mem_union_left _ ha)⟩
      exact big.not_ge ((Nat.mul_le_mul_left s (card_le_card sub)).trans (ok w n))
    have miss : hits G (A ∪ Y) w W < j :=
      lt_of_not_ge fun e => out (mem_filter.mpr ⟨wb,e⟩)
    apply (bit₁ _).trans
    apply le_trans _ (single_le_sum p (mem_univ w))
    unfold F bit
    rw [ite_eq_left (And.intro big miss)]
  · rw [Program.sumE _ _ F,← card_univ,← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro w _
    by_cases big : Fintype.card V < s*(cluster G (A ∪ Y) w).card
    · simpa [F,big] using missed_heavy h w j big
    · simpa [F,big,bit] using (δpos j).le

omit [Fintype V] in
theorem live_eq {H : SimpleGraph V} {W : List V}
    (h : ∀ a ∈ A ∪ W.toFinset, G.dist a = H.dist a) :
    live G A B W j = live H A B W j := by
  apply filter_congr
  intro w _
  suffices hits G A w W = hits H A w W by rw [this]
  induction W with
  | nil => rfl
  | cons z W ih =>
    have e (x : V) : G.dist x z = H.dist x z := by
      rw [dist_comm,h z (by simp),dist_comm]
    have c : Closer G A w z ↔ Closer H A w z :=
      forall_congr' fun a => forall_congr' fun _ => by rw [e w,e a]
    have t := ih (fun a ha => h a (by simp at ha ⊢; tauto))
    simp only [hits,c,t]

end
end Oracle
