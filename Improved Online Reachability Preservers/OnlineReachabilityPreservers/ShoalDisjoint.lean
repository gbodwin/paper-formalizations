import OnlineReachabilityPreservers.ShoalNetwork
import OnlineReachabilityPreservers.ShoalFifths

/-! Removing collisions between all three layers. Both satellites
precede the central vertex on a path, and their landing profiles are
opposite. This makes the conflict relation functional and of girth
at least four. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shoal
open Finset River
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows : Fin p → List (Fin n)}
  {K : Finset (Pos n p)} {x i y : Pos n p}

theorem Outlet.landing (h : Outlet rows W i y) :
    Landing rows W y.2 y.1 := by
  obtain ⟨_,_,_,a,b,turn,_,_⟩ := h
  obtain ⟨B,C,D,back⟩ := turn.returnPath
  have lt : (rows y.1).idxOf y.2 < (rows y.1).idxOf b :=
    lt_of_not_ge fun rev => turn.gap.not_ge (Nat.div_le_div_right rev)
  exact ⟨b,B,C,D,⟨turn.low.1,turn.high.2.1,lt⟩,turn.gap,back⟩

theorem apart (left : Inlet rows W x i) {j} (right : Outlet rows W j y) : x ≠ y := by
  rintro rfl
  exact left.2.2.1 right.landing

theorem Outlet.step (h : Outlet rows W i y) : Before rows y.1 y.2 i.2 := by
  obtain ⟨_,_,_,_,_,turn,_,_⟩ := h
  exact turn.low

def Separate (rows : Fin p → List (Fin n)) (W : ℕ) (K : Finset (Pos n p)) :=
  ∃ f g : K → Pos n p, Function.Injective f ∧ Function.Injective g ∧
    (∀ i : K, Inlet rows W (f i) i.val ∧ Outlet rows W i.val (g i)) ∧
    (∀ i j : K, i.val ≠ f j ∧ i.val ≠ g j) ∧ ∀ i j : K, f i ≠ g j

theorem reduce (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (pack : Pack rows W K) :
    ∃ U ⊆ K, Separate rows W U ∧ 2*K.card ≤ 5*U.card := by
  classical
  obtain ⟨f,g,fi,gi,paths⟩ := pack
  let r (i j : K) := i.val = f j ∨ i.val = g j
  have single : Seat.Single r univ := by
    intro i _ j _ k _ h h'
    rcases h with a|a <;> rcases h' with b|b
    · exact fi (a.symm.trans b)
    · exact (apart (paths j).1 (paths k).2 (a.symm.trans b)).elim
    · exact (apart (paths k).1 (paths j).2 (b.symm.trans a)).elim
    exact gi (a.symm.trans b)
  have step {i j} (e : r i j) : Before rows i.val.1 i.val.2 j.val.2 := by
    rcases e with eq|eq
    · rw [eq]; exact (paths j).1.2.2.2.1
    rw [eq];exact (paths j).2.step
  have long : Long r := by
    constructor
    · exact fun _ e => (step e).2.2.false
    · intro i j e d
      have a := step e
      have b := step d
      by_cases same : i.val.1 = j.val.1
      · rw [same] at a
        exact a.2.2.asymm b.2.2
      have eq := meet same a.1 b.2.1 a.2.1 b.1
      exact a.2.2.ne (congrArg (rows i.val.1).idxOf eq)
    exact fun a b c => safe (step a) (step b) (step c)
  obtain ⟨S,_,free,size⟩ := fifths univ single long
  let U := S.image Subtype.val
  have sub : U ⊆ K := by
    intro i m
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    exact j.property
  let q (i : U) : K := ⟨i.val,sub i.property⟩
  have iq : Function.Injective q := fun i j e => Subtype.ext (congrArg (fun x : K => x.val) e)
  have on (i : U) : q i ∈ S := by
    obtain ⟨j,hj,e⟩ := mem_image.mp i.property
    exact (show j = q i from Subtype.ext e) ▸ hj
  have count : U.card = S.card := card_image_of_injective _ Subtype.val_injective
  refine ⟨U,sub,⟨f ∘ q,g ∘ q,fi.comp iq,gi.comp iq,fun i => paths (q i),?_,
    fun i j => apart (paths (q i)).1 (paths (q j)).2⟩,?_⟩
  · intro i j
    exact not_or.mp (free _ (on i) _ (on j))
  rw [count]
  simpa using size

end OnlineReachabilityPreservers.Shoal
