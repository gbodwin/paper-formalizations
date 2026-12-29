import VFTEmulators.PolicyExact
namespace VFTEmulators.Policy.Input
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ}
  (X : Input V) (f : ℕ) (c : Coins V d) {a e : Sym2 V} {p : V × V}

open Thin
local notation "N" => Fintype.card V
/-- To keep the exact unit coefficient on d²m even counting both
orientations, thin by 128 times the CP11 scale at each of the three stages. -/
def wide (n : ℕ) := 128*K n

theorem short_len (m j n : ℕ) :
    len m (j*wide n) (L n) = len (m/128) (j*K n) (L n) := by
  unfold len wide
  rw [Nat.div_div_eq_div_mul,show j*(128*K n) = 128*(j*K n) by ring]

theorem thinArm (b : Bool) (B : Key V → Graph V) (sub : ∀ i, B i ⊆ X.later f c i) (h : ℕ) :
    ∃ R ⊆ X.S f c, R.card ≤ len (X.S f c).card (wide N) (L N) ∧
      ∀ i, wide N * (h+(f+1)) ≤ (B i).card →
        h ≤ ((B i).filter fun a => arm b a i.2 ∈ R).card := by
  have kp : 0 < wide N := by unfold wide K; have := logpos N; positivity
  have ok (i : Key V) (j) (m : j ∈ B i) := (mem_filter.mp (sub i m)).2.2
  by_cases large : h ≤ (N+1)^2
  · refine Thin.family (X.S f c) B (fun i a => arm b a i.2) ?_ ?_ kp
      ((Nat.mul_le_mul_left _ large).trans_lt keyroom)
    · intro i j hj
      obtain ⟨a,m,rfl⟩ := mem_image.mp hj
      have mem := (mem_filter.mp (ok i a m)).2.2
      obtain ⟨ax,_,_,ay,_⟩ := (middle_iff (e := a) rfl).mp mem
      cases b
      · exact ay.2
      exact ax.2
    intro i e
    exact X.multiplicity f c _ b _ (fun a ha => ok i a (mem_filter.mp ha).1)
      (fun _ ha => (mem_filter.mp ha).2)
  refine ⟨∅,empty_subset _,by simp,fun i hi => ?_⟩
  have u := hi.trans (Dual.graph_order _)
  have l := Nat.mul_le_mul_right (h+(f+1)) kp
  nlinarith

def slackPaths (n f : ℕ) := wide n * (wide n * (f*wide n + (f+1)) + (f+1))

theorem thinLater (hf : 0 < f) :
    ∃ R T : Graph V, R ⊆ X.S f c ∧ T ⊆ X.S f c ∧
      R.card ≤ 2*len (X.S f c).card (wide N) (L N) ∧
      T.card ≤ len (X.S f c).card (f*wide N) (L N) ∧
      ∀ i : Key V, slackPaths N f ≤ (X.later f c i).card →
        ∃ a ∈ T, a ∈ X.later f c i ∧ arm true a i.2 ∈ R ∧ arm false a i.2 ∈ R := by
  obtain ⟨A,asub,asz,left⟩ := X.thinArm f c true (X.later f c) (fun _ => Subset.rfl)
    (wide N * (f*wide N + (f+1)))
  let B := fun i : Key V => (X.later f c i).filter fun a => arm true a i.2 ∈ A
  obtain ⟨D,dsub,dsz,right⟩ := X.thinArm f c false B (fun _ => filter_subset ..) (f*wide N)
  let E := fun i : Key V => (B i).filter fun a => arm false a i.2 ∈ D
  have kp : 0 < wide N := by unfold wide K; have := logpos N; positivity
  have sz : Fintype.card (Key V) < 2^L N :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (N+1)^2)).trans_lt keyroom
  obtain ⟨T,sub,small,pick⟩ := sample (X.S f c) E
    (fun _ => (filter_subset ..).trans ((filter_subset ..).trans (filter_subset ..)))
    (Nat.mul_pos hf kp) sz
  refine ⟨A ∪ D,T,union_subset asub dsub,sub,(card_union_le ..).trans (by omega),small,?_⟩
  intro i big
  obtain ⟨a,ha,ht⟩ := pick i (right i (left i big))
  obtain ⟨first,second⟩ := mem_filter.mp ha
  obtain ⟨later0,first0⟩ := mem_filter.mp first
  exact ⟨a,ht,later0,mem_union_left _ first0,mem_union_right _ second⟩
theorem slackPaths_le (n : ℕ) (hf : 0 < f) : slackPaths n f ≤ 5*f*wide n^3 := by
  have h : 0 < wide n := by unfold wide K; have := logpos n; positivity
  have h1 : wide n ≤ wide n^2 := Nat.le_self_pow (by decide) _
  have h2 : wide n^2 ≤ wide n^3 := Nat.pow_le_pow_right h (by decide)
  calc
    _ ≤ wide n * (wide n * (f*wide n + 2*f) + 2*f) := by unfold slackPaths; gcongr <;> omega
    _ = f*wide n^3 + 2*f*wide n^2 + 2*f*wide n := by ring
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left f h2, Nat.mul_le_mul_left f (h1.trans h2)]

theorem compactRecord (hf : 0 < f) :
    ∃ b : Code V f ((X.S f c).card/128), (∀ i ∈ X.marked f b c, (c i).val ≠ 0) ∧
      ∀ i, slackPaths N f ≤ (X.later f c i).card → X.screen f b i := by
  obtain ⟨R,T,sub,ts,sz,small,cover⟩ := X.thinLater f c hf
  rw [short_len] at small
  have aux (m : ℕ) : len m (wide N) (L N) = len (m/128) (K N) (L N) := by
    simpa using short_len m 1 N
  rw [aux] at sz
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

theorem residual {m : ℕ} (b : Code V f m)
    (h : ∀ i, slackPaths N f ≤ (X.later f c i).card → X.screen f b i) :
    (X.trials f c).card ≤ (X.marked f b c).card + N^2*slackPaths N f := by
  let U := X.trials f c \ X.marked f b c
  have few (p : V × V) : (U.filter fun i => i.2 = p).card ≤ slackPaths N f := by
    let B := U.filter fun i => i.2 = p
    by_cases has : B.Nonempty
    · obtain ⟨i,hi,low⟩ := B.exists_min_image (fun j => X.rank j.1) has
      obtain ⟨iu,ip⟩ := mem_filter.mp hi
      obtain ⟨it,no⟩ := mem_sdiff.mp iu
      have lt : (X.later f c i).card < slackPaths N f := lt_of_not_ge fun g =>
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
