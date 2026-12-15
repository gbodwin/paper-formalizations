import OnlineReachabilityPreservers.DeltaTrace

/-! A sufficient pair of order tests inside each block. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Delta
open Finset River
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
  {S : Finset (Fin p)} {P : Fin p} {u x y v : Fin n}

noncomputable def ends (rows : Fin p → List (Fin n)) (S : Finset (Fin p))
    (P : Fin p) (x : Fin n) := insert x (univ.filter (Via rows S P x))

noncomputable def starts (rows : Fin p → List (Fin n)) (S : Finset (Fin p))
    (P : Fin p) (y : Fin n) := insert y (univ.filter fun x => x ∈ rows P ∧ Via rows S P x y)

noncomputable def lo (rows : Fin p → List (Fin n)) (S : Finset (Fin p))
    (P : Fin p) (x : Fin n) :=
  (ends rows S P x).inf' ⟨x,mem_insert_self ..⟩ (rows P).idxOf

noncomputable def hi (rows : Fin p → List (Fin n)) (S : Finset (Fin p))
    (P : Fin p) (y : Fin n) :=
  (starts rows S P y).sup (rows P).idxOf

theorem Via.bounds (path : Via rows S P x y) (on : x ∈ rows P) :
    lo rows S P x ≤ (rows P).idxOf y ∧ (rows P).idxOf x ≤ hi rows S P y :=
  ⟨inf'_le _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,path⟩)),
    le_sup (f := (rows P).idxOf) (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,on,path⟩))⟩

theorem shield_iff (vu : Before rows P v u) :
    Shield rows S P u v ↔ lo rows S P u < (rows P).idxOf v ∧
      (rows P).idxOf u < hi rows S P v := by
  constructor
  · rintro ⟨⟨a,path,lt⟩,⟨b,gt,rev⟩⟩
    exact ⟨(path.bounds vu.2.1).1.trans_lt lt.2.2,gt.2.2.trans_le (rev.bounds gt.2.1).2⟩
  rintro ⟨low,high⟩
  obtain ⟨a,on,eq⟩ := exists_mem_eq_inf' (s := ends rows S P u) ⟨u,mem_insert_self ..⟩ (rows P).idxOf
  obtain ⟨b,hb,eh⟩ := exists_mem_eq_sup (starts rows S P v) ⟨v,mem_insert_self ..⟩ (rows P).idxOf
  unfold lo at low
  unfold hi at high
  rw [eq] at low
  rw [eh] at high
  have path : Via rows S P u a := by
    rcases mem_insert.mp on with rfl|h
    · exact (vu.2.2.not_ge low.le).elim
    exact (mem_filter.mp h).2
  have rev : b ∈ rows P ∧ Via rows S P b v := by
    rcases mem_insert.mp hb with rfl|h
    · exact (vu.2.2.not_ge high.le).elim
    exact (mem_filter.mp h).2
  have ma : a ∈ rows P := by obtain ⟨_,_,_,_,_,_,m,_⟩ := path; exact m
  exact ⟨⟨a,path,ma,vu.1,low⟩,b,⟨vu.2.1,rev.1,high⟩,rev.2⟩

theorem Turn.between (t : Turn rows W T P u x y v) : Before rows P v u := by
  have lt := (t.lowEq.symm.trans_lt t.gap).trans_eq t.highEq.symm
  exact ⟨t.low.2.1,t.high.1,lt_of_not_ge fun le => lt.not_ge (Nat.div_le_div_right le)⟩

/-- For the unrestricted choice S = univ this asks that both scores be
nondecreasing on each marked block. For a restricted choice, compare
possible return endpoints to those guaranteed using S alone. -/
def Ordered (rows : Fin p → List (Fin n)) (W : ℕ) (S : Finset (Fin p))
    (T : Fin p → Finset (Fin n)) : Prop :=
  ∀ ⦃P a b⦄, W < (rows P).length → a ∈ T P → b ∈ T P → Before rows P a b →
    (rows P).idxOf a/W = (rows P).idxOf b/W →
    lo rows S P a ≤ lo rows univ P b ∧ hi rows univ P a ≤ hi rows S P b

theorem Ordered.ready (ord : Ordered rows W S T) : Ready rows W S T := by
  intro i a b c d t
  obtain ⟨B,C,D,route⟩ := t.returnPath
  have via : Via rows univ i b c := ⟨B,mem_univ _,C,mem_univ _,D,mem_univ _,route⟩
  obtain ⟨l,r⟩ := via.bounds t.high.2.1
  obtain ⟨ma,mb,mc,md⟩ := t.marked
  have ea := (ord t.long ma mb t.high t.highEq).1
  have ed := (ord t.long mc md t.low t.lowEq).2
  exact (shield_iff t.between).mpr ⟨(ea.trans l).trans_lt t.low.2.2,
    t.high.2.2.trans_le (r.trans ed)⟩

end OnlineReachabilityPreservers.Delta
