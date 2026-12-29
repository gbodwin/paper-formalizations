import Oracle.Phase

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V A B : Type} {G : SimpleGraph V} {k l : ℕ}

theorem Program.divE (t : Program V A k) (f : A → ℚ) (a : ℚ) :
    t.E G (fun x => f x/a) = t.E G f / a := by
  simp only [div_eq_inv_mul,Program.scale]

theorem Program.swap (t : Program V A k) (u : Program V B l) (f : A → B → ℚ) :
    t.E G (fun a => u.E G (f a)) = u.E G (fun b => t.E G (fun a => f a b)) := by
  induction t with
  | ret => rfl
  | ask x y z t v it iv =>
    simp only [E]
    by_cases h : Bet G x y z <;> simp [h,it,iv]
  | draw s ne g ih =>
    simp only [E,ih,Program.divE]
    rw [Program.sumE _ s (fun i b => (g i).E G (fun a => f a b))]

theorem draws_mono {X : Finset V} (h : X.Nonempty) (m : ℕ) {f g : Finset V → ℚ}
    (i : ∀ Y, Y.card ≤ m → f Y ≤ g Y) :
    (draws h m).E G f ≤ (draws h m).E G g := by
  induction m generalizing f g with
  | zero => exact i ∅ le_rfl
  | succ m ih =>
    simp only [draws,Program.E,Program.mapE]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro x _
    exact ih fun Y c => i _ ((card_insert_le _ _).trans (by omega))

def Flex (P : SimpleGraph V → Prop) (R : SimpleGraph V → A → Prop)
    (k : ℕ) (e : SimpleGraph V → ℚ) :=
  ∃ t : Program V A k, ∀ G, P G → t.E G (fun a => bit (¬R G a)) ≤ e G

variable {P : SimpleGraph V → Prop} {R : SimpleGraph V → A → Prop}
  {S : SimpleGraph V → B → Prop} {d : ℚ} {e : SimpleGraph V → ℚ}

theorem adaptive [Nonempty B] (q : Solves P R k d)
    (nonneg : ∀ G, P G → 0 ≤ e G)
    (cont : ∀ a, (∃ G, P G ∧ R G a) → Flex (fun G => P G ∧ R G a) S l e) :
    Flex P S (l+k) (fun G => e G+d) := by
  obtain ⟨t,ht⟩ := q
  have each (a) : Flex (fun G => P G ∧ R G a) S l e := by
    by_cases h : ∃ G, P G ∧ R G a
    · exact cont a h
    · exact ⟨.ret (Classical.arbitrary B),fun H p => (h ⟨H,p⟩).elim⟩
  choose u hu using each
  refine ⟨t.bind u,fun G p => ?_⟩
  rw [Program.E_bind]
  apply le_trans (b := t.E G (fun a => e G + bit (¬R G a)))
  · apply Program.mono
    intro a
    by_cases h : R G a
    · simpa [h,bit] using hu a G ⟨p,h⟩
    · have b : (u a).E G (fun x => bit (¬S G x)) ≤ (u a).E G (fun _ => 1) :=
        (u a).mono fun _ => bit₁ _
      have := nonneg G p
      simp [bit,h] at b ⊢
      linarith
  · rw [Program.addE,Program.const]
    exact add_le_add_right (ht G p) _

theorem mix [Nonempty A] {X : Finset V} (h : X.Nonempty) (n : ℕ)
    (f : SimpleGraph V → Finset V → ℚ)
    (q : ∀ Y : Finset V, Y.card ≤ n → Flex P R k (fun G => f G Y)) :
    Flex P R k (fun G => (draws h n).E G (f G)) := by
  have each (Y : Finset V) : ∃ t : Program V A k, ∀ G, P G → Y.card ≤ n →
      t.E G (fun a => bit (¬R G a)) ≤ f G Y := by
    by_cases c : Y.card ≤ n
    · obtain ⟨t,ht⟩ := q Y c
      exact ⟨t,fun G p _ => ht G p⟩
    · exact ⟨.ret (Classical.arbitrary A),fun _ _ z => (c z).elim⟩
  choose t ht using each
  refine ⟨(draws h n).bind t,fun G p => ?_⟩
  rw [Program.E_bind]
  exact draws_mono h n fun Y c => ht Y G p c

end
end Oracle
