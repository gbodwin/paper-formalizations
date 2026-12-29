import VFTEmulators.LiveOutput
namespace VFTEmulators.Live.Input
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ}
  (X : Input V) (f : ℕ) (c : Coins V d) {a e : Sym2 V} {p : V × V}

def arm (b : Bool) (e : Sym2 V) (p : V × V) :=
  if b then s((orientation e).1,p.1) else s((orientation e).2,p.2)

theorem light (he : e ∈ X.S f c) {i j : V}
    (hi : i ∉ X.fault f c e) (hj : j ∉ X.fault f c e)
    (edge0 : Adj (X.S f c) i j) (lt : X.rank s(i,j) < X.rank e) :
    cost X.G (X.pre f c e).2 (undirected X.W) (X.fault f c e) i j ≤ X.W e := by
  have g := X.input f c he
  have h : Adj (X.pre f c e).1.toFinset i j :=
    ⟨edge0.1, ((X.viewAt f c g).1 _).mpr ⟨edge0.2,lt⟩⟩
  obtain ⟨_,_,_,_,l,small⟩ := X.splitAt g
  exact (edge _ hi hj (h.mono (X.sub f c (X.past e)).2)).trans
    ((edge _ hi hj (edge0.mono (fun _ m => X.input f c m))).trans (small _ ((l _).mp lt)))

theorem detour (he : e ∈ X.S f c) {i j : V}
    (hi : i ∉ X.fault f c e) (hj : j ∉ X.fault f c e)
    (a : Adj (X.S f c) (orientation e).1 i) (b : Adj (X.S f c) i j)
    (q : Adj (X.S f c) j (orientation e).2)
    (l : X.rank s((orientation e).1,i) < X.rank e)
    (m : X.rank s(i,j) < X.rank e) (r : X.rank s(j,(orientation e).2) < X.rank e) : False := by
  obtain ⟨_,u,v,far⟩ := X.chosen f c he
  rw [undirected,orient_eq] at far
  apply far.not_ge
  refine (tri _ _ _ _ i _).trans ((add_le_add (X.light f c he u hi a l)
    ((tri _ _ _ _ j _).trans (add_le_add (X.light f c he hi hj b m)
      (X.light f c he hj v q r)))).trans ?_)
  calc
    _ = ((3 : ℕ) : ℝ≥0∞)*X.W e := by push_cast; ring
    _ ≤ _ := mul_le_mul' (by exact_mod_cast (by decide : 3 ≤ 5)) le_rfl

def other (b : Bool) (e : Sym2 V) := if b then (orientation e).2 else (orientation e).1

theorem overlap (he : (e,p) ∈ X.trials f c) (ha : (a,p) ∈ X.trials f c)
    (b : Bool) (same : arm b a p = arm b e p) (lt : X.rank a < X.rank e) :
    other b a ∈ X.fault f c e := by
  obtain ⟨_,ie,h⟩ := mem_filter.mp he
  obtain ⟨_,ia,g⟩ := mem_filter.mp ha
  obtain ⟨ax,lx,fx,ay,ly,fy,_⟩ := (middle_iff (e := e) rfl).mp h
  obtain ⟨bx,tx,_,by',ty,_,_⟩ := (middle_iff (e := a) rfl).mp g
  have mid : Adj (X.S f c) (orientation a).1 (orientation a).2 := by
    have adj : s((orientation a).1,(orientation a).2) ∈ X.S f c := by rw [orient_eq]; exact ia
    exact ⟨X.simple _ _ (X.input f c adj),adj⟩
  by_contra free
  cases b
  · have eq : (orientation a).2 = (orientation e).2 := by simp [arm] at same; grind
    exact X.detour f c ie fx free ax bx.rev (eq ▸ mid) lx
      (by rw [Sym2.eq_swap]; exact tx.trans lt) (by simp only [other, Bool.false_eq_true, ↓reduceIte]; rw [← eq,orient_eq]; exact lt)
  · have eq : (orientation a).1 = (orientation e).1 := by simp [arm] at same; grind
    exact X.detour f c ie free fy (eq ▸ mid) by' ay.rev
      (by simp only [other, ↓reduceIte]; rw [← eq,orient_eq];exact lt) (ty.trans lt) (by rw [Sym2.eq_swap];exact ly)

theorem multiplicity (p : V × V) (b : Bool) (B : Graph V)
    (sub : ∀ a ∈ B, (a,p) ∈ X.trials f c) (same : ∀ a ∈ B, arm b a p = e) :
    B.card ≤ f+1 := by
  by_cases h : B.Nonempty
  · obtain ⟨i,hi,top⟩ := B.exists_max_image X.rank h
    have ins (j) (hj : j ∈ B) := (mem_filter.mp (sub j hj)).2.1
    have small : (B.erase i).card ≤ (X.fault f c i).card := by
      apply card_le_card_of_injOn (other b)
      · intro j hj
        obtain ⟨ne,m⟩ := mem_erase.mp hj
        exact X.overlap f c (sub i hi) (sub j m) b ((same j m).trans (same i hi).symm)
          (lt_of_le_of_ne (top j m) (fun eq => ne (X.inj f c (ins j m) (ins i hi) eq)))
      intro j hj k hk eq
      have eq' := (same j (mem_erase.mp hj).2).trans (same k (mem_erase.mp hk).2).symm
      have o : orientation j = orientation k := by
        cases b <;> simp [arm,other] at eq eq' <;> apply Prod.ext <;> grind
      exact (orient_eq j).symm.trans ((congrArg (fun z : V × V => s(z.1,z.2)) o).trans (orient_eq k))
    rw [← card_erase_add_one hi]
    exact Nat.add_le_add_right (small.trans (X.chosen f c (ins _ hi)).1) _
  simp [not_nonempty_iff_eq_empty.mp h]

end
end VFTEmulators.Live.Input
