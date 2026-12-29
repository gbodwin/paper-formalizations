import Critical
import Boundary
namespace BH.Source
open Finset MeasureTheory
abbrev Point := ℝ × ℝ
abbrev Label := ℕ × Point
abbrev Step := ℕ → ℕ → Point

noncomputable def track (F : Step) (a : Label) (i : ℕ) :=
  a.2 + ∑ t ∈ range i, F a.1 t

theorem track_next (F : Step) (a : Label) (i : ℕ) :
    track F a (i+1) = track F a i + F a.1 i := by
  simp [track,sum_range_succ,add_assoc]

noncomputable def verts (F : Step) (L : ℕ) (a : Label) : Finset Label := by
  classical
  exact (range L).image fun t => (t,track F a t)

theorem on_track (F : Step) (L : ℕ) (a : Label) (i : ℕ) (x : Point) :
    (i,x) ∈ verts F L a ↔ i < L ∧ track F a i = x := by
  classical
  simp [verts]

theorem parallel (F : Step) (L : ℕ) (a b : Label) (eq : a.1 = b.1) (ne : a ≠ b) :
    Disjoint (verts F L a) (verts F L b) := by
  apply disjoint_left.mpr
  rintro ⟨i,x⟩ ha hb
  have h := ((on_track _ _ _ _ _).mp ha).2.trans ((on_track _ _ _ _ _).mp hb).2.symm
  unfold track at h
  rw [eq] at h
  exact ne (Prod.ext eq (add_right_cancel h))

def Ordered (F : Step) : Prop := ∀ j k, j ≤ k → ∀ i,
    (F j i).2 ≤ (F k i).2 ∧ ((F j i).2 = (F k i).2 → F j i = F k i)

noncomputable def diff (F : Step) (a b : Label) (i : ℕ) :=
  (track F b i).2 - (track F a i).2

theorem diff_next (F : Step) (a b : Label) (i : ℕ) :
    diff F a b (i+1) = diff F a b i + ((F b.1 i).2 - (F a.1 i).2) := by
  simp only [diff, track_next,Prod.snd_add]
  ring

theorem no_return {F : Step} (ord : Ordered F) (a b : Label) (h : a.1 ≤ b.1)
    {i j : ℕ} (hi : track F a i = track F b i) (hj : track F a j = track F b j)
    (t : ℕ) (l : i ≤ t) (r : t ≤ j) : track F a t = track F b t := by
  have mono : Monotone (diff F a b) := by
    apply monotone_nat_of_le_succ
    intro u
    rw [diff_next]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (ord _ _ h _).1)
  have flat (u : ℕ) (hu : i ≤ u) (hu' : u ≤ j) : diff F a b u = 0 := by
    have low : diff F a b i = 0 := by simp [diff,hi]
    have top : diff F a b j = 0 := by simp [diff,hj]
    exact le_antisymm ((mono hu').trans top.le) (low.ge.trans (mono hu))
  induction t, l using Nat.le_induction with
  | base => exact hi
  | succ t ht ih =>
    have e := flat (t+1) (by omega) r
    rw [diff_next,flat t ht (by omega),zero_add] at e
    rw [track_next,track_next,ih (by omega),(ord _ _ h _).2 (sub_eq_zero.mp e).symm]

open Classical in
theorem segment {F : Step} (ord : Ordered F) (L : ℕ) (a b : Label)
    (i z : ℕ) (x y : Point)
    (ai : (i,x) ∈ verts F L a) (aj : (i+z,y) ∈ verts F L a)
    (bi : (i,x) ∈ verts F L b) (bj : (i+z,y) ∈ verts F L b) :
    z+1 ≤ common (verts F L) a b := by
  simp only [on_track] at ai aj bi bj
  have left := ai.2.trans bi.2.symm
  have right := aj.2.trans bj.2.symm
  have same (t : ℕ) (l : i ≤ t) (r : t ≤ i+z) : track F a t = track F b t := by
    rcases le_total a.1 b.1 with h|h
    · exact no_return ord a b h left right t l r
    exact (no_return ord b a h left.symm right.symm t l r).symm
  have eq : (Icc i (i+z)).card = z+1 := by rw [Nat.card_Icc]; omega
  rw [← eq]
  apply card_le_card_of_injOn (fun t => (t,track F a t))
  · intro t ht
    obtain ⟨l,r⟩ := mem_Icc.mp ht
    exact mem_inter.mpr ⟨(on_track _ _ _ _ _).mpr ⟨by omega,rfl⟩,
      (on_track _ _ _ _ _).mpr ⟨by omega,(same t l r).symm⟩⟩
  exact fun _ _ _ _ h => congrArg Prod.fst h

open Classical in
theorem meet_hits {Ω : Type} (F : Ω → Step) (L : ℕ) (a b : Label) (w : Ω) :
    common (verts (F w) L) a b ≤
      (hits (fun i ω => diff (F ω) a b i) L w).card := by
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨i,x⟩ hm
    obtain ⟨u,v⟩ := mem_inter.mp hm
    rw [on_track] at u v
    exact mem_filter.mpr ⟨mem_range.mpr u.1,by simp [diff,u.2,v.2]⟩
  rintro ⟨i,x⟩ h ⟨j,y⟩ h' (eq : i = j)
  subst j
  have h₁ := ((on_track _ _ _ _ _).mp (mem_inter.mp h).1).2
  have h₂ := ((on_track _ _ _ _ _).mp (mem_inter.mp h').1).2
  exact Prod.ext rfl (h₁.symm.trans h₂)

open Classical in
def Small (F : Step) (L n q : ℕ) (a b : Label) : Prop :=
    common (verts F L) a b ≤ 1 ∨
    (common (verts F L) a b : ℝ) ≤ 8*q*Real.log n / ((b.1:ℝ) - a.1)

open Classical in
def Loads (F : Step) (L n q : ℕ) (I : Finset Label) : Prop :=
    ∀ (i z : ℕ), 0 < z → ∀ (x y : Point),
    ((I.filter fun a => (i,x) ∈ verts F L a ∧ (i+z,y) ∈ verts F L a).card:ℝ)
      ≤ max (16*q*Real.log n / z) 1

open Classical in
theorem loads_of_small {F : Step} (ord : Ordered F) (L n q : ℕ) (I : Finset Label)
    (small : ∀ a ∈ I, ∀ b ∈ I, a.1 < b.1 → Small F L n q a b) : Loads F L n q I := by
  intro i z hz x y
  exact pair_load (verts F L) Prod.fst z n q hz (i,x) (i+z,y) I
    (fun a _ b _ => parallel F L a b)
    (fun a _ b _ => segment ord L a b i z x y) small

end BH.Source
