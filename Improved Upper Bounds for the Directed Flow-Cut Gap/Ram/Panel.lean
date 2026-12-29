import Ram.Grid
import Ram.Sort
namespace Directed.Ram
open Serial Maker Adaptive Finset
variable {X V : Type} [LinearOrder V] [Fintype V] {m K : ℕ}

def build : Panel X → ℕ
 | .leaf _ => 3
 | .split a b l r => 24+5*a.length+5*b.length+build l+build r

def panelFee (m k : ℕ) := 3+k*(27+10*m)
theorem demand_fee (x : X) (l : List X) (h : bounded m (demandPlan x l)) :
    build (demandPlan x l) ≤ panelFee m l.length := by
  induction l with
  | nil => simp [build,demandPlan,panelFee]
  | cons a l ih =>
    rw [demandPlan] at h ⊢
    simp only [List.length_cons,panelFee,Nat.succ_mul l.length]
    split
    · simp only [build]; omega
    next e =>
      rw [ite_eq_right e] at h
      obtain ⟨u,_,v,_,z⟩ := h
      have q := ih z
      simp only [build]
      unfold panelFee at q
      omega

theorem split_fee (a : ℚ) (l : List ℚ) (h : bounded m (Serial.splitAt K a l)) :
    build (Serial.splitAt K a l) ≤ panelFee m l.length := by
  induction l generalizing a with
  | nil => simp [build,Serial.splitAt,panelFee]
  | cons b l ih =>
    rw [Serial.splitAt] at h ⊢
    obtain ⟨u,_,v,_,z⟩ := h
    have q := ih b z
    simp only [build,List.length_cons,panelFee,Nat.succ_mul l.length]
    unfold panelFee at q
    omega

def request (P : Finset (Pair V)) (xs : List ↥P) := @sift _ (ord P) xs
theorem request_spec (P : Finset (Pair V)) (xs : List ↥P) (hx : xs.toFinset=P.attach)
    (hd : xs.Nodup) (live : P.Nonempty) :
    (request P xs).1 = ordered P ∧ (request P xs).2 ≤ sortFee (Fintype.card V^2) ∧
      build (pick P live) ≤ panelFee (Fintype.card V^2) (Fintype.card V^2) := by
  let _ := ord P
  have q := Fair.card_bound P
  have l : xs.length = P.card := by
    rw [← List.toFinset_card_of_nodup hd,hx,card_attach]
  refine ⟨?_,sort_le (l.trans_le q),?_⟩
  · rw [request,(sift_spec xs).1]
    have h : xs.toFinset = P.attach := hx
    apply congrArg (@arrange _ (ord P))
    convert h using 2
  apply (demand_fee _ _ (pick_spec P live).1).trans
  rw [(sorted P).2.2]
  unfold panelFee
  gcongr

def breaks (u f : V → ℚ) :=
  ((ids V).map f ++ (ids V).map fun i => f i+u i).filter (fun x => decide (0<x ∧ x<1))

theorem break_spec (u f : V → ℚ) :
    (sift (breaks u f)).1 = (points u f).sort (· ≤ ·) ∧
    (sift (breaks u f)).2 ≤ sortFee (2*Fintype.card V) ∧
    ((points u f).sort (· ≤ ·)).length ≤ 2*Fintype.card V := by
  have e : (breaks u f).toFinset = points u f := by
    ext x; simp [breaks,points,or_and_right]
  have h : (breaks u f).length ≤ 2*Fintype.card V := by
    unfold breaks
    apply (List.length_filter_le ..).trans
    simp [two_mul]
  refine ⟨by rw [(sift_spec _).1,e],sort_le h,?_⟩
  rw [length_sort,← e]
  exact (List.toFinset_card_le _).trans h
end Directed.Ram
