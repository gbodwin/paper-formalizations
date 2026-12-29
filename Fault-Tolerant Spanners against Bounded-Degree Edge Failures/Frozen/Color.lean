prelude
import JointCover
import Init.Data.List.Nat.Range
/-! Bipartite edge coloring, allowing parallel jobs. -/
namespace Palette
open JointCover
variable {X V : Type} {atV : Bool → X → V} {jobs : List (X × Nat)}
  {x y : V} {i j b : Nat}

def Proper (atV : Bool → X → V) (jobs : List (X × Nat)) : Prop :=
  ∀ s, jobs.Pairwise fun a b => atV s a.1 = atV s b.1 → a.2 ≠ b.2

theorem unique (h : Proper atV jobs) {a b : X × Nat} {s : Bool}
    (ha : a ∈ jobs) (hb : b ∈ jobs)
    (he : atV s a.1 = atV s b.1) (hc : a.2 = b.2) : a = b := by
  induction jobs with
  | nil => contradiction
  | cons p tail ih =>
    have hw := (List.pairwise_cons.mp (h s)).1
    rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · exact False.elim (hw _ hb he hc)
    · exact False.elim (hw _ ha1 he.symm hc.symm)
    · exact ih (fun t => (List.pairwise_cons.mp (h t)).2) ha1 hb

def Free (atV : Bool → X → V) (jobs : List (X × Nat)) (s : Bool) (v : V) (c : Nat) :=
  ∀ a ∈ jobs, atV s a.1 = v → a.2 ≠ c

theorem available [DecidableEq V] {s : Bool} {v : V}
    (h : mass jobs (fun a => hit v (atV s a.1)) < b) :
    ∃ c, c < b ∧ Free atV jobs s v c := by
  apply Classical.byContradiction
  intro bad
  let w := fun (c : Nat) (a : X × Nat) => hit v (atV s a.1) * hit c a.2
  have lo : mass (List.range b) (fun _ => 1) ≤
      mass (List.range b) (fun c => mass jobs (w c)) := by
    apply mono
    intro c hc
    apply Nat.le_of_not_gt
    intro hz
    apply bad
    refine ⟨c,List.mem_range.mp hc,?_⟩
    intro a ha he hi
    have ka := summand ha (w c)
    rw [show w c a = 1 by simp [w,hit,he,hi]] at ka
    exact Nat.not_le_of_lt hz ka
  rw [mconst,List.length_range,Nat.mul_one,swapMass] at lo
  apply Nat.not_le_of_lt h (Nat.le_trans lo _)
  apply mono
  intro a _
  have hc : mass (List.range b) (fun c => hit c a.2) ≤ 1 := by
    apply one_owner List.nodup_range (j := a.2)
    · intro c _; unfold hit; split <;> decide
    · intro c _ hn; simp [hit,hn]
  by_cases e : atV s a.1 = v
  · simpa [w,hit,e] using hc
  · simp [w,hit,e,mconst]

inductive Reach (atV : Bool → X → V) (jobs : List (X × Nat)) (x : V)
    (i j : Nat) : Bool → V → Prop
  | root : Reach atV jobs x i j false x
  | go {a : X × Nat} (ha : a ∈ jobs) (hj : a.2 = j)
      (h : Reach atV jobs x i j false (atV false a.1)) :
      Reach atV jobs x i j true (atV true a.1)
  | back {a : X × Nat} (ha : a ∈ jobs) (hi : a.2 = i)
      (h : Reach atV jobs x i j true (atV true a.1)) :
      Reach atV jobs x i j false (atV false a.1)

theorem across (h : Proper atV jobs) (hx : Free atV jobs false x i)
    {a : X × Nat} (ha : a ∈ jobs) (hc : a.2 = i ∨ a.2 = j) :
    Reach atV jobs x i j false (atV false a.1) ↔ Reach atV jobs x i j true (atV true a.1) := by
  constructor
  · intro hr
    rcases hc with hi | hj
    · generalize he : atV false a.1 = v at hr
      cases hr with
      | root => exact False.elim (hx a ha he hi)
      | back hb hb' hr =>
        obtain rfl := unique h ha hb he (hi.trans hb'.symm)
        exact hr
    · exact .go ha hj hr
  · intro hr
    rcases hc with hi | hj
    · exact .back ha hi hr
    · generalize he : atV true a.1 = v at hr
      cases hr with
      | go hb hb' hr =>
        obtain rfl := unique h ha hb he (hj.trans hb'.symm)
        exact hr

def switch (i j c : Nat) := if c = i then j else if c = j then i else c

theorem undo (i j c : Nat) : switch i j (switch i j c) = c := by
  unfold switch
  by_cases h : c = i <;> by_cases k : c = j <;> by_cases g : j = i <;> simp_all

noncomputable def dye (atV : Bool → X → V) (jobs : List (X × Nat)) (x : V)
    (i j : Nat) (s : Bool) (v : V) (c : Nat) : Nat := by
  classical
  exact if Reach atV jobs x i j s v then switch i j c else c

theorem color [DecidableEq V] (atV : Bool → X → V) (xs : List X)
    (h : ∀ s v, mass xs (fun p => hit v (atV s p)) ≤ b) :
    ∃ jobs : List (X × Nat), jobs.map Prod.fst = xs ∧ Proper atV jobs ∧
      ∀ a ∈ jobs, a.2 < b := by
  classical
  induction xs with
  | nil => exact ⟨[],rfl,fun _ => .nil,by simp⟩
  | cons p tail ih =>
    obtain ⟨js,hjs,hp,hb⟩ := ih (by
      intro s v
      have hh := h s v
      rw [mcons] at hh
      omega)
    have miss (s : Bool) : ∃ c, c < b ∧ Free atV js s (atV s p) c := by
      apply available
      have hh := h s (atV s p)
      rw [mcons,show hit (atV s p) (atV s p) = 1 by simp [hit],← hjs] at hh
      simp only [mass,List.map_map,Function.comp_def] at hh ⊢
      omega
    obtain ⟨i,hi,hx⟩ := miss false
    obtain ⟨j,hj,hy⟩ := miss true
    let R := Reach atV js (atV false p) i j
    let d := dye atV js (atV false p) i j
    let paint := fun a : X × Nat => (a.1, d false (atV false a.1) a.2)
    have inj (s v c c') (e : d s v c = d s v c') : c = c' := by
      unfold d dye at e
      split at e
      · simpa only [undo] using congrArg (switch i j) e
      · exact e
    have local_color (s) (a) (ha : a ∈ js) :
        (paint a).2 = d s (atV s a.1) a.2 := by
      cases s
      · rfl
      · by_cases hcc : a.2 = i ∨ a.2 = j
        · simp only [paint,d,dye,across hp hx ha hcc]
        · have hn : switch i j a.2 = a.2 :=
            by simp [switch,show a.2 ≠ i from fun e => hcc (.inl e),
              show a.2 ≠ j from fun e => hcc (.inr e)]
          simp [paint,d,dye,hn]
    have new : Proper atV (js.map paint) := by
      intro s
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ (hp s)
      intro a z ha hz hne he eq
      change atV s a.1 = atV s z.1 at he
      rw [local_color s a ha,local_color s z hz,he] at eq
      exact hne he (inj _ _ _ _ eq)
    refine ⟨(p,j)::js.map paint,by simp [paint,Function.comp_def,hjs],?_,?_⟩
    · intro s
      refine List.pairwise_cons.mpr ⟨?_,new s⟩
      intro z hz he eq
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      change atV s p = atV s a.1 at he
      change j = (paint a).2 at eq
      rw [local_color s a ha,← he] at eq
      cases s
      · have h0 : d false (atV false p) i = j := by
          simp [d,dye,Reach.root,switch]
        exact hx a ha he.symm (inj _ _ _ _ (eq.symm.trans h0.symm))
      · have no : ¬R true (atV true p) := by
          intro hr
          generalize hq : atV true p = v at hr
          cases hr with
          | go hb' hc _ => exact hy _ hb' hq.symm hc
        have h0 : d true (atV true p) j = j := by
          unfold R at no
          simp [d,dye,no]
        exact hy a ha he.symm (inj _ _ _ _ (eq.symm.trans h0.symm))
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz'
      · exact hj
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz'
      change d false (atV false a.1) a.2 < b
      have hh := hb a ha
      unfold d dye switch
      split <;> first | assumption | (split <;> first | assumption | (split <;> assumption))
end Palette
