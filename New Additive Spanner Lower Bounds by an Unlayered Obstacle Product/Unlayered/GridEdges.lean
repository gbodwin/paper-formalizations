import Unlayered.Demands
import Unlayered.Spanners

namespace Unlayered.Grid
open SimpleGraph Base Finset
noncomputable section
open scoped Classical

variable {w h r : ℕ} {W : Finset Vec} (hg : Conditions w h r W)

theorem onRay_iff (a : Index w h r W) (j : ℕ) :
    (∃ u, OnRay a.1.val a.2.val j u) ↔ j ≤ len hg a := by
  obtain ⟨_,⟨hx,hy⟩,_,_,_,hm,_⟩ := spec hg a
  obtain ⟨hd,_,hd',_⟩ := hg.shape _ a.2.property
  have h₁ : 1 ≤ x a.1.val := by unfold x; omega
  have h₂ : 1 ≤ y a.1.val := by unfold y; omega
  have h₃ := a.1.property.1
  have hp : 0 < a.2.val.1 := by omega
  constructor
  · rintro ⟨u,hu,_⟩
    have hu' : x u ≤ w := by unfold x; omega
    by_contra! hj
    have hh := mul_le_mul_of_nonneg_right
      (show (len hg a : ℤ) + 1 ≤ j by omega) hp.le
    linarith
  · intro hj
    have hw : x (target hg a) ≤ w := by unfold x; omega
    have hh : y (target hg a) ≤ h := by unfold y; omega
    have hle : (j : ℤ) ≤ len hg a := by omega
    exact cell (by linarith [mul_nonneg (Int.natCast_nonneg j) hp.le])
      (by linarith [mul_le_mul_of_nonneg_right hle hp.le])
      (by linarith [mul_nonneg (Int.natCast_nonneg j) hd'])
      (by linarith [mul_le_mul_of_nonneg_right hle hd'])

def point (a : Index w h r W) (j : ℕ) :=
  if hj : j ≤ len hg a then Classical.choose ((onRay_iff hg a j).mpr hj) else a.1.val

theorem coords (a : Index w h r W) {j : ℕ} (hj : j ≤ len hg a) :
    OnRay a.1.val a.2.val j (point hg a j) := by
  rw [point,dite_eq_left hj]
  exact Classical.choose_spec ((onRay_iff hg a j).mpr hj)

def edge (a : Index w h r W) (j : ℕ) := s(point hg a j,point hg a (j+1))
def pathEdges (a : Index w h r W) := (range (len hg a)).image (edge hg a)

theorem edge_unique {a b : Index w h r W} {i j : ℕ} (hi : i < len hg a) (hj : j < len hg b)
    (he : edge hg a i = edge hg b j) : a = b ∧ i = j := by
  let z (u : Cell w h) := (x u,y u)
  have ez (a : Index w h r W) (i : ℕ) (hi : i < len hg a) :
      z (point hg a (i+1)) = z (point hg a i) + a.2.val := by
    obtain ⟨h₁,h₂⟩ := coords hg a hi.le
    obtain ⟨h₃,h₄⟩ := coords hg a (show i+1 ≤ len hg a from hi)
    apply Prod.ext <;> simp only [z,Prod.fst_add,Prod.snd_add,h₁,h₂,h₃,h₄,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]
  obtain ⟨h₁,h₂⟩ := coords hg a hi.le
  obtain ⟨h₃,h₄⟩ := coords hg b hj.le
  have hown := owner (s := z a.1.val) (t := z b.1.val) (i := i) (j := j)
    (by unfold z x; simp) (by unfold z x; simp) a.1.property.1 b.1.property.1
    (hg.shape _ a.2.property).1 (hg.shape _ b.2.property).1
  have eq : a.2.val = b.2.val ∧ z a.1.val = z b.1.val ∧ (i : ℤ) = j := by
    apply hown
    dsimp only [z]
    rw [← h₁,← h₂,← h₃,← h₄]
    change z (point hg a i) = z (point hg b j) ∧
      z (point hg a i) + a.2.val = z (point hg b j) + b.2.val ∨
      z (point hg a i) = z (point hg b j) + b.2.val ∧
      z (point hg a i) + a.2.val = z (point hg b j)
    rw [← ez a i hi,← ez b j hj]
    rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact Or.inl ⟨congrArg z ha,congrArg z hb⟩
    · exact Or.inr ⟨congrArg z ha,congrArg z hb⟩
  exact ⟨Prod.ext (Subtype.ext (ext _ _ (congrArg Prod.fst eq.2.1) (congrArg Prod.snd eq.2.1)))
    (Subtype.ext eq.1),Int.ofNat_inj.mp eq.2.2⟩

theorem disjoint : ((univ : Finset (Index w h r W)) : Set (Index w h r W)).PairwiseDisjoint (pathEdges hg) := by
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro e ha hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,he⟩ := mem_image.mp hb
  exact hab (edge_unique hg (mem_range.mp hi) (mem_range.mp hj) he.symm).1

theorem path_card (a : Index w h r W) : (pathEdges hg a).card = len hg a := by
  unfold pathEdges
  rw [card_image_iff.mpr,card_range]
  intro i hi j hj he
  exact (edge_unique hg (mem_range.mp hi) (mem_range.mp hj) he).2


theorem subpath {a b : Cell w h} (hd : Directed r W a b) :
    s(a,b) ∈ univ.biUnion (pathEdges hg) := by
  obtain ⟨s,hs,v,hv,i,ha,hb⟩ := hd
  let z : Index w h r W := (⟨s,hs⟩,⟨v,hv⟩)
  have hi : i+1 ≤ len hg z := (onRay_iff hg z _).mp ⟨b,hb⟩
  refine mem_biUnion.mpr ⟨z,mem_univ _,mem_image.mpr ⟨i,mem_range.mpr hi,?_⟩⟩
  have he (j : ℕ) (u : Cell w h) (hj : j ≤ len hg z) (hu : OnRay s v j u) :
      point hg z j = u :=
    ext _ _ ((coords hg z hj).1.trans hu.1.symm) ((coords hg z hj).2.trans hu.2.symm)
  rw [edge,he _ a (by omega) ha,he _ b hi hb]

theorem partition : edges (graph w h r W) = univ.biUnion (pathEdges hg) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [edges,mem_edgeFinset,mem_edgeSet,graph,fromRel_adj]
    constructor
    · rintro ⟨_,h|h⟩
      · exact subpath hg h
      · rw [Sym2.eq_swap]
        exact subpath hg h
    · intro hh
      obtain ⟨z,_,he⟩ := mem_biUnion.mp hh
      obtain ⟨i,hi,he⟩ := mem_image.mp he
      have hj := mem_range.mp hi
      have hd : Directed r W (point hg z i) (point hg z (i+1)) :=
        ⟨_,z.1.property,_,z.2.property,i,coords hg z hj.le,coords hg z hj⟩
      have hn : point hg z i ≠ point hg z (i+1) := by
        intro h
        have hx := (coords hg z hj.le).1
        have ht := (coords hg z (show i+1 ≤ len hg z from hj)).1
        have hs := z.1.property.1
        have hc : 1 ≤ x z.1.val := by unfold x; omega
        have hp := (hg.shape _ z.2.property).1
        rw [h] at hx
        simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at ht
        omega
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hn,Or.inl hd⟩
      · exact ⟨Ne.symm hn,Or.inr hd⟩

theorem edge_count : (edges (graph w h r W)).card =
    ∑ a : Index w h r W, len hg a := by
  rw [partition hg,card_biUnion (disjoint hg)]
  exact sum_congr rfl (fun a _ => path_card hg a)

theorem bounds : (pairs hg).card * w ≤ 2 * (edges (graph w h r W)).card * r ∧
    (edges (graph w h r W)).card * r ≤ (pairs hg).card * (2*w) := by
  have hh (a : Index w h r W) :
      w ≤ 2 * len hg a * r ∧ len hg a * r ≤ 2*w := by
    obtain ⟨_,_,_,_,_,_,hl,hu,_⟩ := spec hg a
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩
  have hp : (pairs hg).card = Fintype.card (Index w h r W) := by
    rw [pair_count hg,count hg]
  rw [hp,edge_count hg]
  constructor
  · have hl := sum_le_sum (s := univ) (fun a _ => (hh a).1)
    simpa only [← Finset.sum_mul,← Finset.mul_sum, sum_const,card_univ,smul_eq_mul] using hl
  · have hu := sum_le_sum (s := univ) (fun a _ => (hh a).2)
    simpa only [← Finset.sum_mul,sum_const,card_univ,smul_eq_mul,mul_assoc] using hu
end
end Unlayered.Grid
