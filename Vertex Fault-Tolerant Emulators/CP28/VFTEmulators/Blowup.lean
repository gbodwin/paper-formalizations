import VFTEmulators.Protection

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section

variable {V : Type*} [DecidableEq V] {G : Graph V} {m f t : ℕ}

def endpoints (G : Graph V) := G.biUnion fun e => {(orientation e).1,(orientation e).2}

theorem endpoints_bound (G : Graph V) : (endpoints G).card ≤ 2 * G.card := by
  apply card_biUnion_le.trans
  have h := sum_le_card_nsmul G (fun e => ({(orientation e).1,(orientation e).2} : Finset V).card)
    2 (fun e _ => (card_insert_le ..).trans (by simp))
  simpa [mul_comm] using h

theorem endpoints_mem {x y : V} (h : s(x,y) ∈ G) : x ∈ endpoints G ∧ y ∈ endpoints G := by
  have e := Sym2.eq_iff.mp (orient_eq s(x,y))
  constructor <;> apply mem_biUnion.mpr <;> refine ⟨_,h,?_⟩ <;>
    rcases e with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b]

theorem remove_others {x y a b : V} (hne : a ≠ b) (h : s(a,b) ∈ G)
    (ha : a ∉ endpoints G \ {x,y}) (hb : b ∉ endpoints G \ {x,y}) : s(x,y) ∈ G := by
  have both := endpoints_mem h
  have aux : ∀ c ∈ endpoints G, c ∉ endpoints G \ {x,y} → c = x ∨ c = y := by
    intro c hc hn
    by_contra hn'
    exact hn (mem_sdiff.mpr ⟨hc,by simpa using hn'⟩)
  rcases aux a both.1 ha with h1 | h1 <;> rcases aux b both.2 hb with h2 | h2 <;>
    subst a <;> subst b
  · contradiction
  · exact h
  · exact Sym2.eq_swap ▸ h
  · contradiction

theorem guard_sum (G : Graph V) (t : ℕ) (H : Graph (Copies V m)) :
    ∑ e ∈ G, (guards G t H e).card ≤ H.card*t := by
  calc
    _ = ∑ e ∈ G, ∑ h ∈ H, if e ∈ record G t h then 1 else 0 := by
      apply sum_congr rfl
      intro e _
      rw [guards,card_eq_sum_ones,sum_filter]
    _ = ∑ h ∈ H, ∑ e ∈ G, if e ∈ record G t h then 1 else 0 := sum_comm
    _ ≤ _ := by
      apply sum_le_card_nsmul
      intro h _
      rw [← sum_filter,← card_eq_sum_ones]
      exact (card_le_card (show G.filter (fun e => e ∈ record G t h) ⊆ record G t h from
        fun _ a => (mem_filter.mp a).2)).trans (record_size ..).2

variable [Fintype V] {x y : Copies V m} {H : Graph (Copies V m)}

theorem small_guard_forces (hg : girthAbove G t) (h : Emulator (blowup G m) H unitW f t)
    (e : Adj G x.1 y.1) (hsize : 2*(guards G t H s(x.1,y.1)).card ≤ f) :
    s(x,y) ∈ guards G t H s(x.1,y.1) := by
  let E := guards G t H s(x.1,y.1)
  let F := endpoints E \ {x,y}
  have hf : F.card ≤ f := (card_le_card sdiff_subset).trans ((endpoints_bound E).trans hsize)
  have hx : x ∉ F := by simp [F]
  have hy : y ∉ F := by simp [F]
  have h1 : dist (blowup G m) unitW F x y ≤ 1 :=
    edge unitW hx hy (blowup_adj.mpr e)
  have hc := (h F hf x y hx hy).2.trans ((mul_le_mul' le_rfl h1).trans_eq (mul_one _))
  obtain ⟨n,_,hn,S,p,hd⟩ := short_expansion hc
  by_contra miss
  apply (not_le_of_gt (hg _ _ e.2).2)
  exact (project_without p hn hd (fun _ _ ne a b hm =>
    miss (remove_others ne hm a b))).trans (by exact_mod_cast hn)

theorem guard_count (hg : girthAbove G t) (h : Emulator (blowup G m) H unitW f t)
    (e : Sym2 V) (he : e ∈ G) :
    min (m*m) (f/2+1) ≤ (guards G t H e).card := by
  induction e using Sym2.ind with
  | _ u v =>
    by_cases hsize : 2*(guards G t H s(u,v)).card ≤ f
    · let g : Fin m × Fin m → Sym2 (Copies V m) := fun ij => s((u,ij.1),(v,ij.2))
      have ne := (hg _ _ he).1
      have hi : Function.Injective g := by
        rintro ⟨i,j⟩ ⟨i',j'⟩ eq
        simpa [g,ne] using eq
      have sub : univ.image g ⊆ guards G t H s(u,v) := by
        intro a ha
        obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp ha
        exact small_guard_forces (x := (u,i)) (y := (v,j)) hg h ⟨ne,he⟩ hsize
      have hc := card_le_card sub
      rw [card_image_of_injective _ hi] at hc
      exact (min_le_left ..).trans (by simpa using hc)
    · omega

/-- Quantitative independent reduction for §5, with no asymptotic or girth
existence premise hidden in the emulator property. -/
theorem blowup_lower (hg : girthAbove G t) (h : Emulator (blowup G m) H unitW f t) :
    G.card * min (m*m) (f/2+1) ≤ H.card * t := by
  have hc := sum_le_sum (s := G) (fun e he => guard_count hg h e he)
  rw [sum_const,Nat.nsmul_eq_mul] at hc
  exact hc.trans (guard_sum ..)

theorem theorem_1_3_reduction {k : ℕ} (hg : girthAbove G (2*k-1))
    (hm : f ≤ m*m) (h : Emulator (blowup G m) H unitW f (2*k-1)) :
    G.card*f ≤ 4*k*H.card := by
  have h1 : f ≤ 2 * min (m*m) (f/2+1) := by omega
  calc
    _ ≤ G.card*(2 * min (m*m) (f/2+1)) := Nat.mul_le_mul_left _ h1
    _ = 2*(G.card*min (m*m) (f/2+1)) := by ring
    _ ≤ 2*(H.card*(2*k-1)) := Nat.mul_le_mul_left _ (blowup_lower hg h)
    _ ≤ 2*(H.card*(2*k)) := by gcongr; omega
    _ = _ := by ring

end
end VFTEmulators
