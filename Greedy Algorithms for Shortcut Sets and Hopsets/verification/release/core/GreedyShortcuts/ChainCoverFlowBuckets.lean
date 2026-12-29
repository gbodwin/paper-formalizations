import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Nat.Size

/-! Unordered collections of path identifiers for integral-flow extraction.
A bucket has at most one perfect binary block of each size. Operations
preserve the underlying multisets and only descend a single tree at a
proper split. -/
namespace GreedyShortcuts.ChainCoverFlow.Buckets

inductive Block (α : Type*) : ℕ → Type _
  | leaf : α → Block α 0
  | join {h : ℕ} : Block α h → Block α h → Block α (h+1)

variable {α : Type*}

private def blockSize (h : ℕ) : ℕ := 1 <<< h

@[simp] private theorem blockSize_eq (h : ℕ) : blockSize h=2^h := by
  simp [blockSize,Nat.shiftLeft_eq]

def Block.contents {h : ℕ} : Block α h → Multiset α
  | .leaf x => {x}
  | .join left right => left.contents+right.contents

@[simp] theorem Block.contents_card {h : ℕ} (b : Block α h) : b.contents.card = 2^h := by
  induction b with
  | leaf x => simp [contents]
  | @join h left right hl hr =>
    rw [contents,Multiset.card_add,hl,hr,pow_succ,Nat.mul_two]

inductive Slots (α : Type*) : ℕ → Type _
  | nil : Slots α 0
  | cons {h : ℕ} : Option (Block α h) → Slots α h → Slots α (h+1)

private def present {h : ℕ} (b : Option (Block α h)) : Multiset α :=
  match b with
  | none => 0
  | some c => c.contents

def Slots.contents {h : ℕ} : Slots α h → Multiset α
  | .nil => 0
  | .cons here rest => present here + rest.contents

def Slots.empty : (h : ℕ) → Slots α h
  | 0 => .nil
  | h+1 => .cons none (empty h)

@[simp] theorem Slots.empty_contents (h : ℕ) : (empty (α:=α) h).contents = 0 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [empty,contents,present,ih]

/-- A proper split of a block leaves both sides strictly smaller than it,
so each result can use only the lower slots. -/
def splitBlock {h : ℕ} (b : Block α h) (q : ℕ) (h0 : 0<q) (hq : q<2^h) :
    Slots α h × Slots α h :=
  match b with
  | .leaf _ => False.elim (by simp at hq; omega)
  | @Block.join _ d left right =>
    if hlo : q<blockSize d then
      let (take,leave) := splitBlock left q h0 (by simpa using hlo)
      (.cons none take,.cons (some right) leave)
    else if hmid : q=blockSize d then
      (.cons (some left) (Slots.empty d),.cons (some right) (Slots.empty d))
    else
      have hlarge : blockSize d<q := by omega
      have hrem : q-blockSize d<2^d := by rw [blockSize_eq]; rw [pow_succ,Nat.mul_two] at hq; omega
      let (take,leave) := splitBlock right (q-blockSize d) (Nat.sub_pos_of_lt hlarge) hrem
      (.cons (some left) take,.cons none leave)
termination_by structural b

theorem splitBlock_spec {h : ℕ} (b : Block α h) (q : ℕ) (h0 : 0<q) (hq : q<2^h) :
    let out := splitBlock b q h0 hq
    out.1.contents.card=q ∧ out.1.contents+out.2.contents=b.contents := by
  induction b generalizing q with
  | leaf x => simp at hq; omega
  | @join d left right hl hr =>
    simp only [splitBlock,blockSize_eq]
    split
    next hlo =>
      obtain ⟨hcard,hmerge⟩ := hl q h0 hlo
      simp only [Slots.contents,present,zero_add,Block.contents]
      rw [hcard]
      exact ⟨rfl,by rw [← hmerge]; ac_rfl⟩
    next hhi =>
      split
      next hmid =>
        simp [Slots.contents,present,Block.contents,hmid]
      next hn =>
        have hlarge : 2^d<q := by omega
        have hrem : q-2^d<2^d := by rw [pow_succ,Nat.mul_two] at hq; omega
        obtain ⟨hcard,hmerge⟩ := hr (q-2^d) (Nat.sub_pos_of_lt hlarge) hrem
        simp only [Slots.contents,present,zero_add,Block.contents,Multiset.card_add,
          Block.contents_card,hcard]
        exact ⟨by omega,by rw [add_assoc,hmerge]⟩

private def combine {h : ℕ} (a b c : Option (Block α h)) :
    Option (Block α h) × Option (Block α (h+1)) :=
  match a,b,c with
  | some x,some y,z => (z,some (.join x y))
  | some x,none,some z => (none,some (.join x z))
  | none,some y,some z => (none,some (.join y z))
  | some x,none,none => (some x,none)
  | none,some y,none => (some y,none)
  | none,none,z => (z,none)

private theorem combine_spec {h : ℕ} (a b c : Option (Block α h)) :
    let r := combine a b c
    present r.1 + present r.2 = present a + present b + present c := by
  cases a <;> cases b <;> cases c <;> simp [combine,present,Block.contents,add_comm]

def mergeWithCarry : {h : ℕ} → Slots α h → Slots α h → Slots α h × Option (Block α h)
  | 0,.nil,.nil => (.nil,none)
  | _+1,.cons a left,.cons b right =>
    let (lower,carry) := mergeWithCarry left right
    let (top,extra) := combine a b carry
    (.cons top lower,extra)

theorem mergeWithCarry_spec {h : ℕ} (a b : Slots α h) :
    let r := mergeWithCarry a b
    r.1.contents + present r.2 = a.contents+b.contents := by
  induction a with
  | nil => cases b; simp [mergeWithCarry,Slots.contents,present]
  | cons x left ih =>
    cases b with
    | cons y right =>
      let r := mergeWithCarry left right
      let m := combine x y r.2
      change (Slots.cons m.1 r.1).contents + present m.2 =
        (Slots.cons x left).contents + (Slots.cons y right).contents
      rw [Slots.contents,Slots.contents,Slots.contents]
      have hm := combine_spec x y r.2
      have hr := ih right
      change r.1.contents + present r.2 = left.contents + right.contents at hr
      calc
        present m.1 + r.1.contents + present m.2 =
            (present m.1 + present m.2) + r.1.contents := by ac_rfl
        _ = (present x+present y)+(r.1.contents+present r.2) := by rw [hm]; ac_rfl
        _ = _ := by rw [hr]; ac_rfl

/-- Omit the carry when the caller's total capacity rules it out. -/
def merge {h : ℕ} (a b : Slots α h) := (mergeWithCarry a b).1

theorem merge_spec {h : ℕ} (a b : Slots α h)
    (hcap : a.contents.card+b.contents.card < 2^h) : (merge a b).contents = a.contents+b.contents := by
  unfold merge
  have hspec := mergeWithCarry_spec a b
  cases he : (mergeWithCarry a b).2 with
  | none => simpa only [he,present,add_zero] using hspec
  | some c =>
    have hc := congrArg Multiset.card hspec
    simp only [he,present,Multiset.card_add,Block.contents_card] at hc
    omega

def split {h : ℕ} (a : Slots α h) (q : ℕ) (hq : q≤a.contents.card) : Slots α h × Slots α h :=
  if h0 : q=0 then (Slots.empty h,a)
  else
    match a with
    | .nil => False.elim (by simp [Slots.contents] at hq; omega)
    | @Slots.cons _ d none rest =>
      let (take,leave) := split rest q (by simpa [Slots.contents,present] using hq)
      (.cons none take,.cons none leave)
    | @Slots.cons _ d (some b) rest =>
      if hp : q<blockSize d then
        let (take,leave) := splitBlock b q (Nat.pos_of_ne_zero h0) (by simpa using hp)
        let (merged,carry) := mergeWithCarry leave rest
        (.cons none take,.cons carry merged)
      else
        have hr : q-blockSize d ≤ rest.contents.card := by
          rw [blockSize_eq]
          simp only [Slots.contents,present,Multiset.card_add,Block.contents_card] at hq
          omega
        let (take,leave) := split rest (q-blockSize d) hr
        (.cons (some b) take,.cons none leave)
termination_by structural a

theorem split_spec {h : ℕ} (a : Slots α h) (q : ℕ) (hq : q≤a.contents.card) :
    let r := split a q hq
    r.1.contents.card=q ∧ r.1.contents+r.2.contents=a.contents := by
  induction a generalizing q with
  | nil => simp [Slots.contents] at hq; simp [split,hq,Slots.contents]
  | @cons d here rest ih =>
    by_cases h0 : q=0
    · simp [split,h0]
    cases here with
    | none =>
      have hr : q≤rest.contents.card := by simpa [Slots.contents,present] using hq
      unfold split
      simpa only [dite_eq_right h0,Slots.contents,present,zero_add] using ih q hr
    | some b =>
      by_cases hp : q<2^d
      · let s := splitBlock b q (Nat.pos_of_ne_zero h0) hp
        let m := mergeWithCarry s.2 rest
        have hs := splitBlock_spec b q (Nat.pos_of_ne_zero h0) hp
        have hm := mergeWithCarry_spec s.2 rest
        change s.1.contents.card = q ∧ s.1.contents+s.2.contents=b.contents at hs
        change m.1.contents+present m.2=s.2.contents+rest.contents at hm
        unfold split
        simp only [dite_eq_right h0,blockSize_eq,dite_eq_left hp,Slots.contents,present,zero_add]
        change s.1.contents.card=q ∧
          s.1.contents+(present m.2+m.1.contents)=b.contents+rest.contents
        refine ⟨hs.1,?_⟩
        rw [add_comm (present m.2),hm,← add_assoc,hs.2]
      · have hr : q-2^d ≤ rest.contents.card := by
          simp only [Slots.contents,present,Multiset.card_add,Block.contents_card] at hq
          omega
        obtain ⟨hcard,hmerge⟩ := ih (q-2^d) hr
        unfold split
        simp only [dite_eq_right h0,blockSize_eq,dite_eq_right hp,Slots.contents,present,zero_add,
          Multiset.card_add,Block.contents_card,hcard]
        exact ⟨by omega,by rw [add_assoc,hmerge]⟩

theorem Slots.contents_card_lt {h : ℕ} (a : Slots α h) : a.contents.card<2^h := by
  induction a with
  | nil => simp [contents]
  | @cons d b rest ih =>
    simp only [contents,Multiset.card_add,pow_succ,Nat.mul_two]
    cases b <;> simp only [present,Multiset.card_zero,Block.contents_card] <;> omega

def Block.pick {h : ℕ} : Block α h → α
  | .leaf x => x
  | .join left _ => left.pick

theorem Block.pick_mem {h : ℕ} (b : Block α h) : b.pick ∈ b.contents := by
  induction b with
  | leaf x => simp [pick,contents]
  | join left right ih _ => simp [pick,contents,ih]

def Slots.pick {h : ℕ} : Slots α h → Option α
  | .nil => none
  | .cons none rest => rest.pick
  | .cons (some b) _ => some b.pick

theorem Slots.pick_sound {h : ℕ} (a : Slots α h) (x : α) (hx : a.pick = some x) : x ∈ a.contents := by
  induction a with
  | nil => simp [pick] at hx
  | cons here rest ih =>
    cases here with
    | none => simpa only [contents,present,zero_add] using ih hx
    | some b =>
      have he : b.pick = x := Option.some.inj hx
      simp [contents,present,← he,b.pick_mem]

theorem Slots.pick_empty {h : ℕ} (a : Slots α h) : a.pick=none ↔ a.contents=0 := by
  induction a with
  | nil => simp [pick,contents]
  | @cons d here rest ih =>
    cases here with
    | none => simpa only [pick,contents,present,zero_add] using ih
    | some b =>
      simp only [pick,Option.some_ne_none,contents,present,false_iff]
      intro hz
      have hc := congrArg Multiset.card hz
      simp only [Multiset.card_add,Multiset.card_zero,Block.contents_card] at hc
      have := Nat.two_pow_pos d
      omega

theorem split_remaining {h : ℕ} (a : Slots α h) (q : ℕ) (hq : q≤a.contents.card) :
    (split a q hq).2.contents.card=a.contents.card-q := by
  obtain ⟨ht,hu⟩ := split_spec a q hq
  have hs := congrArg Multiset.card hu
  rw [Multiset.card_add,ht] at hs
  omega

/-- Read the total size without visiting any leaves. -/
def Slots.mass {h : ℕ} : Slots α h → ℕ
  | .nil => 0
  | @Slots.cons _ d here rest => (if here.isSome then blockSize d else 0)+rest.mass

@[simp] theorem Slots.mass_eq_card {h : ℕ} (a : Slots α h) : a.mass=a.contents.card := by
  induction a with
  | nil => rfl
  | cons here rest ih => cases here <;> simp [mass,present,contents,ih]

def Slots.single (h : ℕ) (x : α) : Slots α (h+1) :=
  match h with
  | 0 => .cons (some (.leaf x)) .nil
  | d+1 => .cons none (single d x)

@[simp] theorem Slots.single_contents (h : ℕ) (x : α) : (single h x).contents=({x} : Multiset α) := by
  induction h with
  | zero => simp [single,contents,present,Block.contents]
  | succ h ih => simp [single,contents,present,ih]

/-- Fill a bucket by repeatedly merging a single identifier. -/
def Slots.ofList (h : ℕ) (xs : List α) : Slots α (h+1) :=
  xs.foldr (fun x acc => merge (single h x) acc) (empty (h+1))

@[simp] theorem Slots.ofList_contents (h : ℕ) (xs : List α) (hcap : xs.length<2^(h+1)) :
    (ofList h xs).contents=(xs : Multiset α) := by
  induction xs with
  | nil => simp [ofList]
  | cons x xs ih =>
    have hbound : xs.length<2^(h+1) := by simp only [List.length_cons] at hcap; omega
    have hspec := ih hbound
    change (merge (single h x) (ofList h xs)).contents=(↑(x::xs) : Multiset α)
    rw [merge_spec,hspec,single_contents]
    · exact Multiset.singleton_add _ _
    · rw [hspec,single_contents,Multiset.card_singleton,Multiset.coe_card]
      simp only [List.length_cons] at hcap
      omega

/-! The counter charges a unit at each recursive dispatch, including the
terminal call. Creating empty slots and merging two slot lists each
perform one dispatch per level and one terminal dispatch. -/

/-- Count the recursive visits of the same single-branch block split. -/
def splitBlockCounted {h : ℕ} (b : Block α h) (q : ℕ) (h0 : 0<q) (hq : q<2^h) :
    (Slots α h × Slots α h) × ℕ :=
  match b with
  | .leaf _ => False.elim (by simp at hq; omega)
  | @Block.join _ d left right =>
    if hlo : q<blockSize d then
      let (part,visits) := splitBlockCounted left q h0 (by simpa using hlo)
      ((.cons none part.1,.cons (some right) part.2),visits+1)
    else if _ : q=blockSize d then
      ((.cons (some left) (Slots.empty d),.cons (some right) (Slots.empty d)),1+2*(d+1))
    else
      have hlarge : blockSize d<q := by omega
      have hrem : q-blockSize d<2^d := by rw [blockSize_eq]; rw [pow_succ,Nat.mul_two] at hq; omega
      let (part,visits) :=
        splitBlockCounted right (q-blockSize d) (Nat.sub_pos_of_lt hlarge) hrem
      ((.cons (some left) part.1,.cons none part.2),visits+1)
termination_by structural b

theorem splitBlockCounted_spec {h : ℕ} (b : Block α h) (q : ℕ) (h0 : 0<q) (hq : q<2^h) :
    let out := splitBlockCounted b q h0 hq
    out.1 = splitBlock b q h0 hq ∧ out.2 ≤ 2*h+1 := by
  induction b generalizing q with
  | leaf _ => simp at hq; omega
  | @join d left right ihLeft ihRight =>
    simp only [splitBlockCounted,splitBlock,blockSize_eq]
    split
    next hlo =>
      have ih := ihLeft q h0 hlo
      rcases hr : splitBlockCounted left q h0 hlo with ⟨⟨take,leave⟩,visits⟩
      rcases hs : splitBlock left q h0 hlo with ⟨take',leave'⟩
      simp only [hr,hs] at ih ⊢
      exact ⟨by rw [Prod.mk.inj ih.1 |>.1,Prod.mk.inj ih.1 |>.2], by omega⟩
    next hhi =>
      split
      next => exact ⟨rfl,by omega⟩
      next hn =>
        have hp : 0<q-2^d := by omega
        have hb : q-2^d<2^d := by rw [pow_succ,Nat.mul_two] at hq; omega
        have ih := ihRight (q-2^d) hp hb
        rcases hr : splitBlockCounted right (q-2^d) hp hb with ⟨⟨take,leave⟩,visits⟩
        rcases hs : splitBlock right (q-2^d) hp hb with ⟨take',leave'⟩
        simp only [hr,hs] at ih ⊢
        exact ⟨by rw [Prod.mk.inj ih.1 |>.1,Prod.mk.inj ih.1 |>.2], by omega⟩

/-- Count a slot split, including the terminal empty construction or
the one block split and merge when a partial block is found. -/
def splitCounted {h : ℕ} (a : Slots α h) (q : ℕ) (hq : q≤a.contents.card) :
    (Slots α h × Slots α h) × ℕ :=
  if h0 : q=0 then ((Slots.empty h,a),1+(h+1))
  else
    match a with
    | .nil => False.elim (by simp [Slots.contents] at hq; omega)
    | @Slots.cons _ d none rest =>
      let (part,visits) := splitCounted rest q (by simpa [Slots.contents,present] using hq)
      ((.cons none part.1,.cons none part.2),visits+1)
    | @Slots.cons _ d (some b) rest =>
      if hp : q<blockSize d then
        let (part,visits) := splitBlockCounted b q (Nat.pos_of_ne_zero h0) (by simpa using hp)
        let (merged,carry) := mergeWithCarry part.2 rest
        ((.cons none part.1,.cons carry merged),1+visits+(d+1))
      else
        have hr : q-blockSize d ≤ rest.contents.card := by
          rw [blockSize_eq]
          simp only [Slots.contents,present,Multiset.card_add,Block.contents_card] at hq
          omega
        let (part,visits) := splitCounted rest (q-blockSize d) hr
        ((.cons (some b) part.1,.cons none part.2),visits+1)
termination_by structural a

theorem splitCounted_spec {h : ℕ} (a : Slots α h) (q : ℕ) (hq : q≤a.contents.card) :
    let out := splitCounted a q hq
    out.1 = split a q hq ∧ out.2 ≤ 3*h+2 := by
  induction a generalizing q with
  | nil =>
    have hz : q=0 := by simpa [Slots.contents] using hq
    subst q
    simp [splitCounted,split]
  | @cons d head rest ih =>
    by_cases h0 : q=0
    · rw [splitCounted,split]
      simp only [dite_eq_left h0]
      exact ⟨trivial,by omega⟩
    · cases head with
      | none =>
        have hrest : q≤rest.contents.card := by simpa [Slots.contents,present] using hq
        have hh := ih q hrest
        rcases hr : splitCounted rest q hrest with ⟨⟨take,leave⟩,visits⟩
        rcases hs : split rest q hrest with ⟨take',leave'⟩
        rw [splitCounted,split]
        simp only [dite_eq_right h0,hr,hs]
        simp only [hr,hs] at hh
        exact ⟨by rw [Prod.mk.inj hh.1 |>.1,Prod.mk.inj hh.1 |>.2],by omega⟩
      | some b =>
        rw [splitCounted,split]
        simp only [dite_eq_right h0,blockSize_eq]
        split
        next hp =>
          have hpos := Nat.pos_of_ne_zero h0
          have hb := splitBlockCounted_spec b q hpos hp
          rcases hr : splitBlockCounted b q hpos hp with ⟨⟨take,leave⟩,visits⟩
          rcases hs : splitBlock b q hpos hp with ⟨take',leave'⟩
          simp only [hr,hs] at hb ⊢
          exact ⟨by rw [Prod.mk.inj hb.1 |>.1,Prod.mk.inj hb.1 |>.2],by omega⟩
        next hn =>
          have hrest : q-2^d≤rest.contents.card := by
            simp only [Slots.contents,present,Multiset.card_add,Block.contents_card] at hq
            omega
          have hh := ih (q-2^d) hrest
          rcases hr : splitCounted rest (q-2^d) hrest with ⟨⟨take,leave⟩,visits⟩
          rcases hs : split rest (q-2^d) hrest with ⟨take',leave'⟩
          simp only [hr,hs] at hh ⊢
          exact ⟨by rw [Prod.mk.inj hh.1 |>.1,Prod.mk.inj hh.1 |>.2],by omega⟩

def Block.pickCounted {h : ℕ} : Block α h → α × ℕ
  | .leaf x => (x,1)
  | .join left _ =>
    let p := left.pickCounted
    (p.1,p.2+1)

theorem Block.pickCounted_spec {h : ℕ} (b : Block α h) :
    b.pickCounted.1 = b.pick ∧ b.pickCounted.2 = h+1 := by
  induction b with
  | leaf => exact ⟨rfl,rfl⟩
  | join left _ ih _ => simp only [pickCounted,pick,ih.1,ih.2,and_self]

def Slots.pickCounted {h : ℕ} : Slots α h → Option α × ℕ
  | .nil => (none,1)
  | .cons none rest =>
    let p := rest.pickCounted
    (p.1,p.2+1)
  | .cons (some b) _ =>
    let p := b.pickCounted
    (some p.1,p.2+1)

theorem Slots.pickCounted_spec {h : ℕ} (a : Slots α h) :
    a.pickCounted.1 = a.pick ∧ a.pickCounted.2 = h+1 := by
  induction a with
  | nil => exact ⟨rfl,rfl⟩
  | cons b rest ih =>
    cases b with
    | none => simp only [pickCounted,pick,ih.1,ih.2,and_self]
    | some b => simp only [pickCounted,pick,b.pickCounted_spec.1,b.pickCounted_spec.2,and_self]

end GreedyShortcuts.ChainCoverFlow.Buckets
