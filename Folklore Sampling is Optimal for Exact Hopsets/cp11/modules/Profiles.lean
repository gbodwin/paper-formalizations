import RealGrids
namespace BH.Source
open BH.Sample Finset
open Classical
theorem strict_profile {F : Step} {m n q : ℕ} {I : Finset Label}
    (scale : 16*q*Real.log n ≤ (m:ℝ)+1)
    (ord : Ordered F) (reg : Regular F (m+1) n q I) (packed : Packed F m I) :
    Chains.Profile I (fun a => node (track F a)) (m+1) (I.image Prod.fst).card := by
  constructor
  · intro x s hs T sub hit
    apply le_trans _ (packed.2.2.1 s x.2)
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨sub hj,(on_track _ _ _ _ _).mpr ⟨hs,congrArg Prod.snd (hit j hj)⟩⟩
  intro x y s d hd far T sub many hit
  have hx (a : Label) (ha : a ∈ T) : (s,x.2) ∈ verts F (m+1) a :=
    (on_track _ _ _ _ _).mpr ⟨by omega,congrArg Prod.snd (hit a ha).1⟩
  have hy (a : Label) (ha : a ∈ T) : (s+d,y.2) ∈ verts F (m+1) a :=
    (on_track _ _ _ _ _).mpr ⟨far,congrArg Prod.snd (hit a ha).2⟩
  have inj : Set.InjOn Prod.fst (↑T : Set Label) := by
    intro a ha b hb e
    by_contra ne
    exact disjoint_left.mp (parallel _ _ _ _ e ne) (hx a ha) (hx b hb)
  have cnt := incidence T Prod.fst inj (d+1) n q (by omega) (by
    intro a ha b hb lt
    have seg := segment ord (m+1) a b s d x.2 y.2 (hx _ ha) (hy _ ha) (hx _ hb) (hy _ hb)
    rcases reg a (sub ha) b (sub hb) lt with low|low
    · omega
    have gap : (0:ℝ) < (b.1:ℝ)-a.1 := sub_pos.mpr (by exact_mod_cast lt)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr seg) gap.le).trans
      ((le_div_iff₀ gap).mp low))
  have card : (1:ℝ) < T.card := by exact_mod_cast many
  have pos : (0:ℝ) < (↑(d+1:ℕ):ℝ) := by positivity
  have bound := (le_div_iff₀ pos).mp ((le_max_iff.mp cnt).resolve_right (not_le_of_gt card))
  have lim : (T.card:ℝ)*↑(d+1:ℕ) ≤ ↑(m+1:ℕ) := bound.trans (by push_cast; exact scale)
  exact_mod_cast lim

def Basis (A : Layers) (m : ℕ) (F : Step) (I : Finset Label) (b : ℕ) :=
  (∀ a ∈ I, Rigid (net A m) m (node (track F a))) ∧
  Set.InjOn (ends F m) I ∧
  Chains.Profile I (fun a => node (track F a)) (m+1) b

theorem make_basis {A : Layers} {F : Step} {m n q b : ℕ} {I : Finset Label}
    (hm : 1 ≤ m) (scale : 16*q*Real.log n ≤ (m:ℝ)+1)
    (ord : Ordered F) (reg : Regular F (m+1) n q I) (ld : Loads F (m+1) n q I)
    (rig : ∀ a ∈ I, Rigid (net A m) m (node (track F a))) (ranks : (I.image Prod.fst).card ≤ b) :
    Basis A m F I b := by
  have p := pack hm scale ord reg ld
  have z := strict_profile scale ord reg p
  exact ⟨rig,p.1,(fun x i hi T sub hit => (z.1 x i hi T sub hit).trans ranks),z.2⟩

theorem basis4 (M C m q n : ℕ) (hq : 1 ≤ q) (hn : 3 ≤ n) (hm : 1 ≤ m)
    (fit : 4*(m+1)*C ≤ M) (size : (C*q+1-q)*(M/2) ≤ n^2)
    (scale : 16*q*Real.log n ≤ (m:ℝ)+1) :
    ∃ w : Space m ℝ, Basis (grid4 M C (offsets w)) m (shifted m q w) (family4 M C q) (C*q+1-q) := by
  obtain ⟨w,h,reg,ld⟩ := graph4 M C m q n hq hn fit (family4 M C q)
    (by rw [count4];exact size) (start4 M C q hq)
  refine ⟨w,make_basis hm scale (ordered_shifts _ _ _) reg ld (fun a ha => rigid4 (h a ha)) ?_⟩
  have sub : (family4 M C q).image Prod.fst ⊆ ranks4 q C := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact (mem_product.mp hv).1
  simpa only [ranks4,Nat.card_Icc] using card_le_card sub

theorem basis5 (m k n R : ℕ) (hn : 3 ≤ n) (hm : 1 ≤ m) (x y : ℕ → ℝ) (r : ℝ)
    (h : ConvexData k r x y) (hR : 0 < R)
    (safe : (m:ℝ)*(16*r^3/(k+2:ℝ)) ≤ R/8)
    (size : (k+2)*(2*R/3+1-(R+2)/3)^2 ≤ n^2)
    (scale : 16*(↑(k+2:ℕ):ℝ)*Real.log n ≤ (m:ℝ)+1) :
    ∃ w : ChSpace m k, Basis (grid5 R x y (fun i => indexAt m k i w))
      m (chordSteps m k x y w) (family5 R k) (k+2) := by
  obtain ⟨w,U,reg,ld⟩ := graph5 m k n hn x y r R h (by exact_mod_cast hR) safe
    (family5 R k) (by rw [count5];exact size) (start5 R k)
  refine ⟨w,make_basis hm scale (ordered_chords x y (fun i hi => (adjacent h i hi).2) w)
    reg ld (fun a ha => rigid5 (R:=R) (U a ha).1) ?_⟩
  have sub : (family5 R k).image Prod.fst ⊆ range (k+2) := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact (mem_product.mp hv).1
  simpa using card_le_card sub
end BH.Source
