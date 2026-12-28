import RestorableShortestPaths.CoreDataMask

/-!
# Lower-fault rows available to the two-fault search

Only omissions in the local base suffix have stored one-fault records.
A lookup outside it falls back to the base record. We specify exactly
which fallbacks are justified and separately show that the upper search
does not observe any other lookup.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n L B H f bits : Nat} {s x y : Fin n} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {ρ : Family (Fin n)} {e g : Arc (Fin n)}
  {net : Inputs n} {base : Cell n} {D : Data n} {r : Record n}

def FamilyFits (G : Graph (Fin n)) (ρ : Family (Fin n)) (w : Arc (Fin n) → Int)
    (f bits : Nat) : Prop :=
  ∀ F, Valid G F → F.length ≤ f → Fits (G.without F) w (ρ F) bits

def tested (base : Cell n) (H : Nat) (g : Arc (Fin n)) (x : Fin n) : Bool :=
  ((gather base H x).bind (fun r => r.find H g)).isSome

def lowerRows (base : Cell n) (net : Inputs n) (s : Fin n) (bits H B : Nat) : Data n :=
  fun x K => match K with
  | [g] => if tested base H g x then oneRecord base net s g bits H B H x
    else gather base H x
  | _ => none

def Available (ρ : Family (Fin n)) (s x : Fin n) (H : Nat) (g : Arc (Fin n)) : Prop :=
  Avoids (ρ [] s x) g ∨ Window H (ρ [] s x) g

open scoped Classical

def RowSpec (G : Graph (Fin n)) (ρ : Family (Fin n)) (w : Arc (Fin n) → Int)
    (s : Fin n) (H B : Nat) (D : Data n) : Prop :=
  ∀ x g, G.adj g.1 g.2 → ∀ r,
    (D x [g] = some r ↔
      (if Available ρ s x H g then
        Reach (G.without [g]) s x ∧ (ρ [g] s x).length ≤ (ρ [] s x).length+B ∧
          r = record w H (ρ [g] s x)
       else Reach G s x ∧ r = record w H (ρ [] s x)))

theorem Base.tested_iff (h : Base G ρ w s base) (hg : Generated G w (ρ [])) :
    tested base H g x = true ↔ Reach G s x ∧ Window H (ρ [] s x) g := by
  unfold tested
  cases he : gather base H x with
  | none =>
    have hh : ¬ Reach G s x := fun hj => by rw [h.ok.gather hg _ hj] at he; contradiction
    simp [hh]
  | some r =>
    obtain ⟨hj,rfl⟩ := (h.record_iff hg).mp he
    simp [hj,record_find _ (Nat.le_refl H)]

theorem Base.rows (h : Base G ρ w s base) (hg : Generates G f w ρ)
    (hn : Incoming G w net) (hf : 1 ≤ f) (hw : FamilyFits G ρ w f bits)
    (H B : Nat) : RowSpec G ρ w s H B (lowerRows base net s bits H B) := by
  classical
  have hg₀ : Generated G w (ρ []) := hg [] (by simp [Valid]) (Nat.zero_le _)
  intro x g he r
  rw [lowerRows]
  by_cases ht : tested base H g x = true
  · have hh := ((h.tested_iff hg₀).mp ht).2
    have ha : Available ρ s x H g := .inr hh
    simp only [ht,↓reduceIte,ha,h.one_record hg hn he hf (hw _ (one_legal he hf).valid hf),
      one_eligible,hh,true_and]
    tauto
  rw [ite_eq_right ht,h.record_iff hg₀]
  split
  · rename_i ha
    have hav : Avoids (ρ [] s x) g := by
      rcases ha with ha | hh
      · exact ha
      · by_cases hj : Reach G s x
        · exact (ht ((h.tested_iff hg₀).mpr ⟨hj,hh⟩)).elim
        rw [hg₀.miss hj]
        exact avoids_nil
    have heq := hg.stable [] (by simp [Valid]) hf g he s x hav
    have hh : Reach (G.without [g]) s x ↔ Reach G s x :=
      ⟨fun hj => hj.mono (G.without_sub _),fun hj => ((hg₀.hit hj).shortest.walk.delete hav).reach⟩
    rw [← heq,hh];simp
  · rfl

noncomputable def clean (D : Data n) (ρ : Family (Fin n)) (s : Fin n) (H : Nat) : Data n := by
  classical
  exact fun x K => match K with
    | [g] => if Available ρ s x H g then D x [g] else none
    | _ => none

theorem clean_eq (h : Available ρ s x H g) : clean D ρ s H x [g] = D x [g] := by
  simp [clean,h]

theorem clean_sub (h : clean D ρ s H x [g] = some r) :
    Available ρ s x H g ∧ D x [g] = some r := by
  simp [clean] at h
  exact h

theorem RowSpec.valid (h : RowSpec G ρ w s H B D)
    (he : G.adj g.1 g.2) (ha : Available ρ s x H g) :
    D x [g] = some r ↔ Reach (G.without [g]) s x ∧
      (ρ [g] s x).length ≤ (ρ [] s x).length+B ∧ r = record w H (ρ [g] s x) := by
  simpa [ha] using h x g he r

theorem RowSpec.fallback (h : RowSpec G ρ w s H B D)
    (he : G.adj g.1 g.2) (ha : ¬ Available ρ s x H g) :
    D x [g] = some r ↔ Reach G s x ∧ r = record w H (ρ [] s x) := by
  simpa [ha] using h x g he r

end RestorableShortestPaths.Distributed.Truncated
