import Hierarchy.HighFamily
set_option autoImplicit false
namespace Hierarchy.High
open scoped Classical
open Upper Fintype Filter
noncomputable section
variable {V W P Q : Type} {γ s d t : ℕ} {f : ℕ → ℝ}

structure Oracle (V : Type) (γ : ℕ) (f : ℕ → ℝ) (s : ℕ) where
  encode : SimpleGraph V → Bits s
  answer : Bits s → V → V → Option ℝ
  sound : ∀ G : SimpleGraph V, ↑(2*γ+1 : ℕ) ≤ G.egirth → ∀ x y a, answer (encode G) x y = some a →
    G.Reachable x y ∧ (G.dist x y:ℝ) ≤ a
  stretch : ∀ G : SimpleGraph V, ↑(2*γ+1 : ℕ) ≤ G.egirth → ∀ x y, G.Reachable x y →
    ∃ a, answer (encode G) x y = some a ∧ a ≤ f (G.dist x y)

theorem pad_high [Nonempty V] {G : Graph V} (h : Girth G γ) (ι : V ↪ W) :
    Girth (Pad.graph ι G) γ := by
  apply high_of_lower
  intro U k m
  apply le_trans _ (Finset.card_image_le (f := Pad.back ι) (s := U))
  apply lower h _ (m.image _)
  intro x u a
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp u
  obtain ⟨z,mz,e,g⟩ := k y hy (ι a)
  refine ⟨_,Finset.mem_image_of_mem _ mz,e.2.2,?_⟩
  intro eq
  exact g (e.2.1.symm.trans (congrArg ι eq))

theorem lower_bits [Fintype Q] [Nonempty V] (B : Block P Q V d t)
    (g : Girth (B.masked (fun _ => True)) γ) (ι : V ↪ W)
    (O : Oracle W γ f s) (hf : f d < ((d+2*t:ℕ):ℝ)) :
    card Q ≤ s := by
  let H (b : Q → Bool) := Pad.graph ι (B.sample b)
  have high (b : Q → Bool) : Girth (H b) γ := by
    apply pad_high
    apply subGirth g
    rintro x y (e|e)
    · exact .inl ⟨e.1,fun _ _ => trivial⟩
    · exact .inr ⟨e.1,fun _ _ => trivial⟩
  have transfer (a b : Q → Bool) (eq : O.encode (H a).simple = O.encode (H b).simple)
      (q : Q) (ha : a q = true) : b q = true := by
    let x := B.atPort q false
    let y := B.atPort q true
    have p : Shortest (H a) (ι x) (ι y) d := Pad.shortest ι (B.shortest ha)
    obtain ⟨reach,l⟩ := shortest_iff.mp p
    obtain ⟨z,hz,hu⟩ := O.stretch (H a).simple (high a) _ _ reach
    rw [l] at hu
    rw [eq] at hz
    obtain ⟨r,h⟩ := O.sound (H b).simple (high b) _ _ _ hz
    obtain ⟨w,lw⟩ := r.exists_walk_length_eq_dist
    have v : Walk (B.sample b).adj x y w.length := by
      have w' : Walk (H b).adj (ι x) (ι y) w.length := fromMathlib w
      simpa only [Pad.cancel] using w'.map (U := (B.sample b).adj) (Pad.back ι)
        (fun _ _ u => u.2.2)
    by_contra he
    have gap := B.gap (A := fun p => b p = true) (q := q) he v
    rw [lw] at gap
    exact (not_le_of_gt ((h.trans hu).trans_lt hf)) (by exact_mod_cast gap)
  have inj : Function.Injective (fun b => O.encode (H b).simple) := by
    intro a b e
    funext q
    exact Bool.eq_iff_iff.mpr ⟨transfer a b e q,transfer b a e.symm q⟩
  have l := card_le_of_injective _ inj
  simp only [Bits, card_fun,card_bool,card_fin] at l
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp l
end
end Hierarchy.High
