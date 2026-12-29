import VFTEmulators.PolicyThin
namespace VFTEmulators.Policy.Input
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ}
  (X : Input V) (f : ℕ) (c : Coins V d) {a e : Sym2 V} {p : V × V}

open Thin
local notation "N" => Fintype.card V
abbrev Test (V : Type) (f : ℕ) := Sym2 V × (Fin f → Option V)
abbrev Code (V : Type) [Fintype V] (f m : ℕ) :=
  (Fin (2*len m (K (Fintype.card V)) (L (Fintype.card V))) → Option (Sym2 V)) ×
  (Fin (len m (f*K (Fintype.card V)) (L (Fintype.card V))) → Option (Test V f))

def screen {m : ℕ} (b : Code V f m) (i : Key V) :=
  ∃ j ∈ decode b.2, X.rank i.1 < X.rank j.1 ∧
    i.2 ∈ middles (decode b.1) X.rank (fun _ => decode j.2) j.1

def marked {m : ℕ} (b : Code V f m) (c : Coins V d) :=
  (X.trials f c).filter (X.screen f b)

theorem known {m : ℕ} (b : Code V f m) :
    Bet.Predict (fun i => X.rank i.1) (X.marked f b (d := d)) := by
  intro c i j a le
  simp only [marked,mem_filter,X.predictable f c i j a le]

theorem certificate (hf : 0 < f) :
    ∃ b : Code V f (X.S f c).card, (∀ i ∈ X.marked f b c, (c i).val ≠ 0) ∧
      ∀ i, quota N f ≤ (X.later f c i).card → X.screen f b i := by
  obtain ⟨R,T,sub,ts,sz,small,cover⟩ := X.chooseLater f c hf
  have ex (e : Sym2 V) : ∃ w : Fin f → Option V, e ∈ T → decode w = X.fault f c e := by
    by_cases he : e ∈ T
    · obtain ⟨w,h⟩ := encodable _ (X.chosen f c (ts he)).1
      exact ⟨w,fun _ => h⟩
    exact ⟨fun _ => none,fun h => (he h).elim⟩
  choose w hw using ex
  obtain ⟨b,hb⟩ := encodable R sz
  obtain ⟨a,ha⟩ := encodable (T.image (fun e => (e,w e))) (card_image_le.trans small)
  refine ⟨(b,a),?_,?_⟩
  · rintro ⟨e,x,y⟩ h
    obtain ⟨m,j,hj,l,p⟩ := mem_filter.mp h
    change j ∈ decode a at hj
    rw [ha] at hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    apply X.blocked f c _ m l
    refine mem_filter.mpr ⟨mem_univ _,ts hu,?_⟩
    change (x,y) ∈ middles (decode b) X.rank (fun _ => decode (w u)) u at p
    rw [hb,hw u hu] at p
    obtain ⟨g,t,n,g',t',n',ne⟩ := (middle_iff (e := u) rfl).mp p
    exact (middle_iff (e := u) rfl).mpr ⟨g.mono sub,t,n,g'.mono sub,t',n',ne⟩
  rintro ⟨e,x,y⟩ hi
  obtain ⟨j,hj,m,xx,yy⟩ := cover _ hi
  obtain ⟨_,lt,t⟩ := mem_filter.mp m
  refine ⟨(j,w j),?_,lt,?_⟩
  · rw [show decode (b,a).2 = _ from ha]
    exact mem_image_of_mem _ hj
  change (x,y) ∈ middles (decode b) X.rank (fun _ => decode (w j)) j
  rw [hb,hw j hj]
  obtain ⟨ax,t1,n,ay,t2,n',ne⟩ := (middle_iff (e := j) rfl).mp (mem_filter.mp t).2.2
  exact (middle_iff (e := j) rfl).mpr ⟨⟨ax.1,xx⟩,t1,n,⟨ay.1,yy⟩,t2,n',ne⟩

theorem leftOver {m : ℕ} (b : Code V f m)
    (h : ∀ i, quota N f ≤ (X.later f c i).card → X.screen f b i) :
    (X.trials f c).card ≤ (X.marked f b c).card + N^2*quota N f := by
  let U := X.trials f c \ X.marked f b c
  have few (p : V × V) : (U.filter fun i => i.2 = p).card ≤ quota N f := by
    let B := U.filter fun i => i.2 = p
    by_cases has : B.Nonempty
    · obtain ⟨i,hi,low⟩ := B.exists_min_image (fun j => X.rank j.1) has
      obtain ⟨iu,ip⟩ := mem_filter.mp hi
      obtain ⟨it,no⟩ := mem_sdiff.mp iu
      have lt : (X.later f c i).card < quota N f := lt_of_not_ge fun g =>
        no (mem_filter.mpr ⟨it,h i g⟩)
      have le : (B.erase i).card ≤ (X.later f c i).card := by
        apply card_le_card_of_injOn Prod.fst
        · intro j hj
          obtain ⟨ne,m⟩ := mem_erase.mp hj
          obtain ⟨ju,jp⟩ := mem_filter.mp m
          have jt := (mem_sdiff.mp ju).1
          have js := (mem_filter.mp jt).2.1
          refine mem_filter.mpr ⟨js,lt_of_le_of_ne (low j m) (fun eq =>
            ne (Prod.ext (X.inj f c js (mem_filter.mp it).2.1 eq.symm) (jp.trans ip.symm))),?_⟩
          rw [ip,← jp];exact jt
        exact fun _ ha _ hb eq => Prod.ext eq ((mem_filter.mp (mem_erase.mp ha).2).2.trans
          (mem_filter.mp (mem_erase.mp hb).2).2.symm)
      exact (card_erase_add_one hi).symm.le.trans (Nat.succ_le_of_lt (le.trans_lt lt))
    change B.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp has]
  have small := card_le_mul_card_image_of_maps_to (s := U) (t := univ) (f := Prod.snd)
    (fun _ _ => mem_univ _) _ (fun p _ => few p)
  rw [card_univ,Fintype.card_prod,mul_comm,← pow_two] at small
  have eq := card_sdiff_add_card_eq_card (show X.marked f b c ⊆ X.trials f c from filter_subset ..)
  unfold U at small
  omega

end
end VFTEmulators.Policy.Input
