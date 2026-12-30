import Hierarchy.HopBase
import Hierarchy.Clock

set_option autoImplicit false
namespace Hierarchy.Hop
noncomputable section
open scoped Classical
variable {V P Q S X : Type} {L r a c : ℕ}
variable (F : Frame P S X L)

def desc (s : S) (f : Bool → P) (i : ℕ) (x : X) (j : ℕ) (y : X) :=
  F.score s f j y < F.score s f i x ∨
  (F.score s f j y = F.score s f i x ∧ (x = F.pos s f i ↔ y = F.pos s f j))

theorem desc.refl (s : S) (f : Bool → P) (i : ℕ) (x : X) :
    desc F s f i x i x := Or.inr ⟨rfl,Iff.rfl⟩

theorem desc.trans {s : S} {f : Bool → P} {i j k : ℕ} {x y z : X}
    (u : desc F s f i x j y) (v : desc F s f j y k z) : desc F s f i x k z := by
  rcases u with u|⟨u,h⟩ <;> rcases v with v|⟨v,g⟩
  · exact Or.inl (v.trans u)
  · exact Or.inl (v.trans_lt u)
  · exact Or.inl (v.trans_le u.le)
  · exact Or.inr ⟨v.trans u,h.trans g⟩

theorem desc.next (s : S) (f : Bool → P) {i : ℕ} {x : X} {p : P}
    (hi : i < L) (ok : F.valid i x p) : desc F s f i x (i+1) (F.next i x p) :=
  (F.compare s f i x p hi ok).imp_right fun ⟨e,_,h⟩ => ⟨e,h.symm⟩

def tag (s : S) (f : Bool → P) (i : ℕ) (x : X) (a z : ℕ) :=
  if x = F.pos s f i then z else if 0 < F.score s f i x then a else 0

theorem tag_le (s : S) (f : Bool → P) (i : ℕ) (x : X) {z : ℕ} (h : z ≤ a) :
    tag F s f i x a z ≤ a := by unfold tag; split <;> first | omega | split <;> omega

theorem pin {s : S} {f : Bool → P} {i j : ℕ} {x y : X} {z w : ℕ}
    (hi : i ≤ L) (hj : j ≤ L) (hw : w ≤ a) (h : desc F s f i x j y)
    (gain : tag F s f i x a z < tag F s f j y a w) :
    x = F.pos s f i ∧ y = F.pos s f j := by
  have hu := tag_le F s f j y hw
  have left : F.score s f i x ≤ 0 := by
    by_contra! hp
    have hn : x ≠ F.pos s f i := by rintro rfl; rw [F.zero _ _ _ hi] at hp; omega
    simp [tag,hn,hp] at gain
    exact hu.not_gt gain
  have right : 0 ≤ F.score s f j y := by
    by_contra! hp
    have hn : y ≠ F.pos s f j := by rintro rfl; rw [F.zero _ _ _ hj] at hp; omega
    simp [tag,hn,not_lt.mpr hp.le] at gain
  obtain ⟨he,eq⟩ := Or.resolve_left h (by omega)
  have hy : y = F.pos s f j := by
    by_contra hn
    simp [tag,hn,not_lt.mpr (he.le.trans left)] at gain
  exact ⟨eq.mpr hy,hy⟩

theorem sparse_gain {g : Q → V → ℕ} {x y : V} {n : ℕ}
    (hc : 0 < c) (uniq : ∀ p q, ¬cheap r c g p x y n → ¬cheap r c g q x y n → p = q) :
    covered r c g x y n := by
  by_cases he : ∀ q, cheap r c g q x y n
  · exact allCheap he
  push Not at he
  obtain ⟨p,h⟩ := he
  refine ⟨{p}, by simpa, ?_⟩
  intro q hq
  by_contra hn
  exact hq (Finset.mem_singleton.mpr (uniq q p hn h))

theorem identify (hL : 2 ≤ L) {ask : Q → Bool → P} (hinj : Function.Injective ask)
    {u v : S × Q} (h : (fun b : Bool => F.pos u.1 (ask u.2) (if b then L else 0)) =
      (fun b : Bool => F.pos v.1 (ask v.2) (if b then L else 0))) : u = v := by
  obtain ⟨e,g⟩ := Shortcut.rigidity F (show 0+2 ≤ L by omega) le_rfl
    (s := u.1) (t := v.1) (f := ask u.2) (g := ask v.2) (congrFun h false) (congrFun h true)
  exact Prod.ext e (hinj g)
end
end Hierarchy.Hop
