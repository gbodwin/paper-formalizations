import OnlineReachabilityPreservers.WillowAshOrder

/-! Admissible scores on a view and the positions whose scores stay in their own blocks. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ash
open Finset Comparison HalfCrossing Crest Willow
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z w : Fin n}
abbrev Score (n p : ℕ) := Fin p → Fin n → ℕ
variable {f : Score n p} {S T : Finset (Cell n p)}

structure Window (src rows : Family n p) (W : ℕ) (f : Score n p) : Prop where
  cap : ∀ i x, f i x ≤ (src i).length/W
  lo : ∀ ⦃i z x⦄, Start rows i z x true → block src W i x ≤ f i z
  hi : ∀ ⦃i z x⦄, Link rows i z x true → f i z ≤ block src W i x

noncomputable def left (src rows : Family n p) (W : ℕ) : Score n p :=
  fun i z => (univ.filter fun a => Start rows i z a true).sup (block src W i)

theorem available (s : Sound src) (S : Finset (Cell n p)) (W : ℕ) :
    Window src (view src S) W (left src (view src S) W) := by
  refine ⟨fun i x => Finset.sup_le fun _ _ => Nat.div_le_div_right List.idxOf_le_length,
    fun _ _ _ a => le_sup (f := block src W _) (mem_filter.mpr ⟨mem_univ _,a⟩),?_⟩
  intro i z x l
  refine Finset.sup_le fun a h => ?_
  have y := (mem_filter.mp h).2
  exact lift_le (s.1 i) (view_sub src S i) (Start.on y) l.1
    (ordered (s.restrict (view_sub src S)) y l)

theorem Window.down (q : Window src (view src S) W f)
    (s : Sound src) (sub : T ⊆ S) : Window src (view src T) W f :=
  ⟨q.cap,fun _ _ _ a => q.lo (a.mono s.1 sub),fun _ _ _ a => q.hi (a.mono s.1 sub)⟩

theorem Window.near (q : Window src rows W f) (nd : (src i).Nodup)
    (sub : (rows i).Sublist (src i)) (le : block src W i z ≤ f i z) :
    ¬ Fork src rows W i z := by
  rintro ⟨_,_,u,v,l,a,lt⟩
  have h : Before rows i v z := a.1
  have vz : block src W i v ≤ block src W i z :=
    Nat.div_le_div_right (listBefore_of_sublist nd sub h).2.2.le
  exact lt.not_ge (vz.trans (le.trans (q.hi l)))

def Paired (src rows : Family n p) (W : ℕ) (f : Score n p) (i : Fin p) (x y : Fin n) :=
  Before rows i x y ∧ f i x = f i y ∧ f i x < block src W i x

theorem Paired.down (e : Paired src (view src T) W f i x y) (s : Sound src) (sub : T ⊆ S) :
    Paired src (view src S) W f i x y :=
  ⟨view_step s.1 sub e.1,e.2⟩

end OnlineReachabilityPreservers.Ash
