import OnlineReachabilityPreservers.DiamondWide

/-! Full exclusion leaves three steps after one reserved reversal. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Fork
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V} {h : ℕ}

def Locked (rows : I → List V) (i : I) (x y : V) : Prop :=
  Before rows i x y ∧
  ∀ ⦃u b v a⦄, (u = x ∨ Before rows i x u) → i ≠ b → Before rows b y v →
    Route rows u v a → a.Nodup → i ∉ a → b ∉ a → a.length ≤ 3 → False

theorem Locked.inward {i : I} {x y z : V} (s : Locked rows i x y)
    (xz : Before rows i x z) (zy : Before rows i z y) : Locked rows i z y := by
  refine ⟨zy,?_⟩
  intro u b v a start ib yv tail clean oi ob small
  refine s.2 ?_ ib yv tail clean oi ob small
  rcases start with rfl|zu
  · exact .inr xz
  exact .inr ⟨xz.1,zu.2.1,lt_trans xz.2.2 zu.2.2⟩

def Protected (rows : I → List V) (h : ℕ) : Prop :=
  ∀ ⦃i x y a⦄, Before rows i x y → Route rows y x a → a.Nodup → i ∉ a →
    a.length ≤ h → Locked rows i x y

theorem protect [Fintype I] [Fintype V] (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) (h+5)) (pos : 0<h) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ 4*h*∑ i, (kept i).length ∧ Protected kept h := by
  classical
  obtain ⟨out,sub,mass,land,labels,routes,_,spec⟩ := reserve rows ss pos
  refine ⟨out,sub,mass,?_⟩
  intro i x y a xy route nd avoid size
  obtain ⟨hit,le,simple,off,short,dead⟩ := spec xy route nd avoid size
  refine ⟨xy,?_⟩
  intro u b v t start ib yv tail clean oi ob small
  have chk : u ∈ rows i ∧ (rows i).idxOf (land i y) ≤ (rows i).idxOf u := by
    rcases start with rfl|xu
    · exact ⟨(sub i).subset xy.1,le⟩
    have step := listBefore_of_sublist (ss i) (sub i) xu
    exact ⟨step.2.1,le.trans step.2.2.le⟩
  have back : ∃ l, Route rows y u l ∧ l.Nodup ∧ l.length ≤ h+1 ∧
      ∀ j ∈ l, j=i ∨ out j = [] := by
    have ry := routes i y
    rcases chk.2.eq_or_lt with eq|lt
    · rw [(List.idxOf_inj hit).mp eq] at ry
      exact ⟨_,ry,simple,by omega,fun j m => .inr (dead j m)⟩
    have step : Before rows i (land i y) u := ⟨hit,chk.1,lt⟩
    refine ⟨_,ry.append (.single step),List.nodup_append_comm.mpr
      (List.nodup_cons.mpr ⟨off,simple⟩),by simp [short],?_⟩
    intro j m
    rcases List.mem_append.mp m with old|last
    · exact .inr (dead j old)
    exact .inl (List.mem_singleton.mp last)
  obtain ⟨l,r,n,s,away⟩ := back
  apply (r.append (tail.lift ss sub)).forbidden _ _ (listBefore_of_sublist (ss b) (sub b) yv)
    (by rw [List.length_append]; omega) free
  · refine List.nodup_append.mpr ⟨n,clean,?_⟩
    rintro j left _ right rfl
    rcases away j left with rfl|gone
    · exact oi right
    obtain ⟨z,hz⟩ := tail.active right
    simp [gone] at hz
  intro mem
  have gone := (away b ((List.mem_append.mp mem).resolve_right ob)).resolve_left ib.symm
  have hy := yv.1
  simp [gone] at hy

end OnlineReachabilityPreservers.Detour.Fork
