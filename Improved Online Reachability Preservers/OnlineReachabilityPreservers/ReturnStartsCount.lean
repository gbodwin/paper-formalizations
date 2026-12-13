import OnlineReachabilityPreservers.ReturnStartsLabel
import OnlineReachabilityPreservers.LocalSourceCounting

/-! Apply the fan bound inside the original blocks of the input.
The number of blocks is measured before either cut. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.AllCrossings
open Finset Detour OrderedExpansion NarrowBudget
open HalfCrossing (Cross block)
local notation "Before" => SourceAudit.BeforeIn
variable {n p k W h : ℕ} {src kept : Fin p → List (Fin n)}
  {i j a c : Fin p} {x y z u v : Fin n}

open HalfCrossing (marked mem_marked)
variable {D L : ℕ}

def Within (src kept : Fin p → List (Fin n)) (W : ℕ) (i : Fin p) (x y : Fin n) :=
  Before kept i x y ∧ block src W i x = block src W i y

def eligible {V : Type} (rows : Fin p → List V) (W : ℕ) :=
  univ.filter fun i => W < (rows i).length

theorem eligible_le {V : Type} (rows : Fin p → List V) (W : ℕ) :
    (eligible rows W).card ≤ p := by
  simpa using card_le_univ (eligible rows W)

theorem eligible_mono {V U : Type} {a : Fin p → List V} {b : Fin p → List U}
    (le : ∀ i, (a i).length ≤ (b i).length) (W : ℕ) :
    (eligible a W).card ≤ (eligible b W).card :=
  card_le_card fun i m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.trans_le (le i)⟩

theorem Ready.long (s : Ready src kept W h) (sub : ∀ i, (kept i).Sublist (src i))
    (on : x ∈ kept i) : i ∈ eligible src W := by
  obtain ⟨y,b,S,_,_,_,_,lt,_⟩ := s on
  have pos : 0 < block src W i x := (Nat.zero_le _).trans_lt lt
  have le : W ≤ (src i).idxOf x :=
    le_of_not_gt fun bad => pos.ne' (Nat.div_eq_of_lt bad)
  exact mem_filter.mpr ⟨mem_univ _,le.trans_lt (List.idxOf_lt_length_of_mem ((sub i).subset on))⟩

theorem scaled_size {A q : ℕ} (hn : 0 < n) (hp : 0 < p)
    (large : 72*max n p ≤ A)
    (treeBound : (A/(12*n)*(A/(36*p)))^2 ≤ q) :
    A^4 ≤ 72^4*(n^2*p^2*q) := by
  let D := A/(12*n)
  let L := A/(36*p)
  have upper {a : ℕ} (pos : 0 < a) (low : a ≤ A) : A ≤ 2*a*(A/a) := by
    have t := Nat.lt_mul_div_succ A pos
    rw [Nat.mul_add,Nat.mul_one] at t
    have : a ≤ a*(A/a) := Nat.le_mul_of_pos_right _ (Nat.div_pos low pos)
    rw [mul_assoc]
    omega
  have nd : A ≤ 2*(12*n)*D := upper (by positivity) (by omega)
  have pl : A ≤ 2*(36*p)*L := upper (by positivity) (by omega)
  calc
    _ = (A*A)^2 := by ring
    _ ≤ (2*(12*n)*D*(2*(36*p)*L))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul nd pl) _
    _ = 24^2*72^2*(n^2*p^2)*(D*L)^2 := by ring
    _ ≤ 24^2*72^2*(n^2*p^2)*q := Nat.mul_le_mul_left _ treeBound
    _ = (24^2*72^2)*(n^2*p^2*q) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem fan_bound (base : Support src kept k) (sub : ∀ i, (kept i).Sublist (src i))
    (supply : Ready src kept W h) (budget : h+4 ≤ k)
    (seed : Fan (Within src kept W) D L
      (Fan (Within src kept W) D L (Fan (Within src kept W) D L (fun _ _ => True))) i x) :
    (D*L)^2 ≤ (eligible src W).card := by
  by_cases hd : D = 0
  · simp [hd]
  by_cases hl : L = 0
  · simp [hl]
  let a : Fin D := ⟨0,by omega⟩
  let f : Fin L := ⟨0,by omega⟩
  obtain ⟨i,first⟩ := seed
  obtain ⟨y,fy⟩ := (first a).2
  choose j second using fun b => (fy b).2
  choose z fz using fun b c => (second b c).2
  choose m third using fun b c d => (fz b c d).2
  let finish : (Fin D × Fin L) × (Fin D × Fin L) → Fin p :=
    fun ⟨⟨c,b⟩,e,d⟩ => m b c d e
  have each (b c d e) : Landing kept (i a) (j b c) (m b c d e) (y b) (z b c d) := by
    obtain ⟨lt,t,ft⟩ := third b c d e
    exact ⟨lt,(second b c).1,(fy b).1.1.2.1,(fz b c d).1.1,(ft f).1.1.1⟩
  have inj : Function.Injective finish := by
    rintro ⟨⟨c,b⟩,e,d⟩ ⟨⟨c',b'⟩,e',d'⟩ same
    change m b c d e = m b' c' d' e' at same
    have right := each b' c' d' e'
    rw [← same] at right
    obtain ⟨by',cj,dz⟩ := label base sub supply budget (each b c d e) right
      ((fy b').1.2.symm.trans (fy b).1.2)
    obtain rfl := y.injective by'
    obtain rfl := (j b).injective cj
    obtain rfl := (z b c).injective dz
    rw [(m b c d).injective same]
  have hit : ∀ w, finish w ∈ eligible src W := by
    rintro ⟨⟨c,b⟩,e,d⟩
    exact supply.long sub (each b c d e).last
  let out w : ↥(eligible src W) := ⟨finish w,hit w⟩
  have unique : Function.Injective out := fun _ _ e => inj (congrArg Subtype.val e)
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,sq] using
    Fintype.card_le_of_injective out unique

theorem volume (ss : ∀ i, (src i).Nodup) (base : Support src kept k)
    (sub : ∀ i, (kept i).Sublist (src i)) (supply : Ready src kept W h) (budget : h+4 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (slots : Fintype.card (ListBlockIndex src W) ≤ 3*p) :
    let A := ∑ i, (kept i).length
    72*max n p ≤ A → A^4 ≤ 72^4*(n^2*p^2*(eligible src W).card) := by
  intro A large
  let T i := (kept i).toFinset
  let pieces := marked src W T
  have nd (j) : (pieces j).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup (ss j.fst))
  have total : (∑ j, (pieces j).length) = A := by
    change (∑ j : Σ i : Fin p, Fin (blockCount (src i).toFinset W), (pieces j).length) = _
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => (MixedBlock.mass _ (ss i) (T i) ?_ W).trans
      (List.toFinset_card_of_nodup ((sub i).nodup (ss i)))
    exact fun x m => List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp m))
  have dis {i j : ListBlockIndex src W} {x} (eq : i.fst = j.fst)
      (left : x ∈ pieces i) (right : x ∈ pieces j) : i = j := by
    by_contra ne
    exact splitListPaths_disjoint ne eq (List.mem_of_mem_filter left) (List.mem_of_mem_filter right)
  have good {j x y} (step : Before pieces j x y) : Within src kept W j.fst x y := by
    have original := (splitListPaths_disjointContiguousPieces src W).project ss
      (listBefore_of_sublist (paths := splitListPaths src W) (cut := pieces)
        (List.filter_sublist.nodup (ss j.fst)) List.filter_sublist step)
    have a := mem_marked.mp step.1
    have b := mem_marked.mp step.2.1
    refine ⟨?_,a.2.1.trans b.2.1.symm⟩
    exact (listBefore_sublist_iff (ss _) (sub _) (List.mem_toFinset.mp a.2.2)
      (List.mem_toFinset.mp b.2.2)).mpr original
  apply scaled_size hn hp large
  let D := A/(12*n)
  let L := A/(36*p)
  have big : 3*(Fintype.card (ListBlockIndex src W)*L+n*D) < ∑ j, (pieces j).length := by
    have d : 12*n*D ≤ A := Nat.mul_div_le ..
    have l : 36*p*L ≤ A := Nat.mul_div_le ..
    have b := Nat.mul_le_mul_right L slots
    rw [mul_assoc] at d l b
    omega
  obtain ⟨_,_,seed⟩ := root pieces nd Sigma.fst (block_parent_mono _ _)
    (fun {_ _ _} => dis) _ (fun {_ _ _} => good) big
  exact fan_bound base sub supply budget seed

end OnlineReachabilityPreservers.AllCrossings
