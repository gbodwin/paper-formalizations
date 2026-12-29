prelude
import Init.Data.List.Impl
import Init.Data.List.Nat.Sum
import Init.Omega
import Init.Classical
/-! Joint embedding of virtual cover routers for arXiv:2309.06696v1, §5.3.
All graphs use labelled undirected edges. Lists account for multiplicities.
The result is conditional on local routing and a single short-demand router. -/
namespace JointCover
variable {X Y V A E J : Type}

def mass (xs : List X) (w : X → Nat) := (xs.map w).sum

@[simp] theorem mnil (w : X → Nat) : mass [] w = 0 := rfl
@[simp] theorem mcons (x : X) (xs : List X) (w : X → Nat) :
    mass (x :: xs) w = w x + mass xs w := by simp [mass]

theorem mjoin (xs : List X) (g : X → List Y) (w : Y → Nat) :
    mass (xs.flatMap g) w = mass xs (fun x => mass (g x) w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, mcons, ← ih]
    simp only [mass, List.map_append, List.sum_append]

theorem mono {xs : List X} {w z : X → Nat} (h : ∀ x ∈ xs, w x ≤ z x) :
    mass xs w ≤ mass xs z := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [mcons, mcons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem summand {xs : List X} {x : X} (hx : x ∈ xs) (w : X → Nat) :
    w x ≤ mass xs w := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [mcons]
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem mconst (xs : List X) (c : Nat) : mass xs (fun _ => c) = xs.length * c := by
  induction xs <;> simp_all [Nat.succ_mul, Nat.add_comm]

theorem mscale (xs : List X) (w : X → Nat) (c : Nat) :
    mass xs (fun x => w x * c) = mass xs w * c := by
  induction xs <;> simp_all [Nat.add_mul]

theorem mplus (xs : List X) (w z : X → Nat) :
    mass xs (fun x => w x + z x) = mass xs w + mass xs z := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [mcons, ih, mcons, mcons]; omega

theorem swapMass (xs : List X) (ys : List Y) (w : X → Y → Nat) :
    mass xs (fun x => mass ys (w x)) = mass ys (fun y => mass xs (fun x => w x y)) := by
  induction xs with
  | nil => simp [mconst]
  | cons x xs ih =>
    simp only [mcons, ih]
    exact (mplus ys (w x) (fun y => mass xs (fun a => w a y))).symm

def hit [DecidableEq X] (x y : X) : Nat := if y = x then 1 else 0

theorem charge [DecidableEq X] {used links : List X}
    (support : ∀ x ∈ used, x ∈ links) {c : Nat}
    (cap : ∀ x, mass used (hit x) ≤ c) (w : X → Nat) :
    mass used w ≤ mass links w * c := by
  calc
    _ ≤ mass used (fun y => mass links (fun x => w x * hit x y)) := by
      apply mono
      intro y hy
      simpa [hit] using summand (support y hy) (fun x => w x * hit x y)
    _ = mass links (fun x => mass used (fun y => w x * hit x y)) :=
      swapMass used links (fun y x => w x * hit x y)
    _ ≤ mass links (fun x => w x * c) := by
      apply mono
      intro x _
      have h := Nat.mul_le_mul_right (w x) (cap x)
      rw [← mscale] at h
      simpa only [Nat.mul_comm] using h
    _ = _ := mscale _ _ _


/-- A walk certificate with a list of edge occurrences. Reversing the walk preserves
the inventory. The list records multiplicity, not traversal order. -/
inductive Trail (ends : A → V × V) : V → V → List A → Prop
  | stay (x : V) : Trail ends x x []
  | step (a : A) : Trail ends (ends a).1 (ends a).2 [a]
  | flip {x y p} : Trail ends x y p → Trail ends y x p
  | join {x y z p q} : Trail ends x y p → Trail ends y z q → Trail ends x z (p ++ q)

def Connects (ends : A → V × V) (links : List A) (L : Nat) (pair : V × V)
    (p : List A) : Prop :=
  Trail ends pair.1 pair.2 p ∧ p.length ≤ L ∧ ∀ a ∈ p, a ∈ links

def AtMost (ends : A → V × V) (links : List A) (L : Nat) (pair : V × V) : Prop :=
  ∃ p, Connects ends links L pair p

def Embeds [DecidableEq E] (virt : A → V × V) (phys : E → V × V)
    (links : List A) (G : List E) (L C : Nat) (b : A → List E) : Prop :=
  (∀ a ∈ links, Connects phys G L (virt a) (b a)) ∧
  (∀ e, mass (links.flatMap b) (hit e) ≤ C)

abbrev Plan (E A : Type) := List (E × List A)
def used (p : Plan E A) := p.flatMap Prod.snd

def Routes [DecidableEq E] [DecidableEq A] (phys : E → V × V) (virt : A → V × V)
    (F : List E) (links : List A) (d R c : Nat) (p : Plan E A) : Prop :=
  (∀ job ∈ p, Connects virt links R (phys job.1) job.2) ∧
  (∀ e ∈ F, d ≤ mass p (fun job => hit e job.1)) ∧
  (∀ a, mass (used p) (hit a) ≤ c)

theorem trail_lift {virt : A → V × V} {phys : E → V × V}
    {b : A → List E} {x y : V} {p : List A}
    (ht : Trail virt x y p)
    (hb : ∀ a ∈ p, Trail phys (virt a).1 (virt a).2 (b a)) :
    Trail phys x y (p.flatMap b) := by
  induction ht with
  | stay v => exact .stay v
  | step a => simpa using hb a (by simp)
  | flip _ ih => exact .flip (ih hb)
  | join _ _ hp hq =>
    rw [List.flatMap_append]
    exact .join (hp (fun a ha => hb a (by simp [ha]))) (hq (fun a ha => hb a (by simp [ha])))

theorem length_budget {xs : List X} {g : X → List Y} {L : Nat}
    (h : ∀ x ∈ xs, (g x).length ≤ L) :
    (xs.flatMap g).length ≤ xs.length * L := by
  rw [List.length_flatMap, ← mconst]
  exact mono (w := fun a => (g a).length) h

variable [DecidableEq E] [DecidableEq A] {phys : E → V × V} {virt : A → V × V}
    {links : List A} {G F : List E} {d R c L C : Nat} {p : Plan E A} {b : A → List E}

omit [DecidableEq A] in
theorem lift_connects {pair : V × V} {as' : List A}
    (he : Embeds virt phys links G L C b) (hp : Connects virt links R pair as') :
    Connects phys (links.flatMap b) (R*L) pair (as'.flatMap b) := by
  refine ⟨trail_lift hp.1 (fun a ha => (he.1 a (hp.2.2 a ha)).1), ?_, ?_⟩
  · exact Nat.le_trans (length_budget (fun a ha => (he.1 a (hp.2.2 a ha)).2.1))
      (Nat.mul_le_mul_right L hp.2.1)
  · intro e h
    obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp h
    exact List.mem_flatMap.mpr ⟨a, hp.2.2 a ha, hb⟩

def liftPlan (b : A → List E) (p : Plan E A) : Plan E E :=
  p.map fun job => (job.1, job.2.flatMap b)

theorem lift_routes (he : Embeds virt phys links G L C b)
    (hp : Routes phys virt F links d R c p) :
    Routes phys phys F (links.flatMap b) d (R*L) (C*c) (liftPlan b p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro job h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    exact lift_connects he (hp.1 j hj)
  · intro e h
    simpa [mass, liftPlan, Function.comp_def] using hp.2.1 e h
  · intro e
    have hs : ∀ a ∈ used p, a ∈ links := by
      intro a h
      obtain ⟨j, hj, ha⟩ := List.mem_flatMap.mp h
      exact (hp.1 j hj).2.2 a ha
    have hc := he.2 e
    rw [mjoin] at hc
    have heq : used (liftPlan b p) = (used p).flatMap b := by
      simp only [used, liftPlan, List.flatMap_map, List.flatMap_assoc]
    rw [heq, mjoin]
    exact Nat.le_trans (charge hs hp.2.2 _) (Nat.mul_le_mul_right c hc)


section Local
variable [DecidableEq V]

def incident (ends : A → V × V) (v : V) (a : A) : Nat :=
  if (ends a).1 = v ∨ (ends a).2 = v then 1 else 0

def load (ends : A → V × V) (D : List A) (v : V) := mass D (incident ends v)

def inside (S : V → Bool) (pair : V × V) := S pair.1 && S pair.2

def restrictTo (phys : E → V × V) (S : V → Bool) (F : List E) :=
  F.filter fun e => inside S (phys e)

def copies (d : Nat) (D : List E) := D.flatMap (List.replicate d)

omit [DecidableEq E] [DecidableEq A] [DecidableEq V] in
theorem copy_mass (d : Nat) (D : List E) (w : E → Nat) :
    mass (copies d D) w = mass D w * d := by
  unfold copies
  rw [mjoin, ← mscale]
  simp only [mass, List.map_replicate, List.sum_replicate_nat, Nat.mul_comm]

omit [DecidableEq E] [DecidableEq A] [DecidableEq V] in
theorem filter_mass (D : List E) (P : E → Bool) (w : E → Nat) :
    mass (D.filter P) w ≤ mass D w := by
  induction D with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.filter_cons, mcons]
    split
    · rw [mcons]; exact Nat.add_le_add_left ih _
    · exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- Local virtual router contract for a multiset D of requests. -/
def Router (phys : E → V × V) (virt : A → V × V) (S : V → Bool)
    (links : List A) (k R c : Nat) : Prop :=
  ∀ D : List E, (∀ e ∈ D, inside S (phys e) = true) → (∀ v, load phys D v ≤ k) →
    ∃ p : Plan E A,
      (∀ job ∈ p, Connects virt links R (phys job.1) job.2) ∧
      (∀ e, mass D (hit e) ≤ mass p (fun job => hit e job.1)) ∧
      (∀ a, mass (used p) (hit a) ≤ c)

/-- Finite Corollary 5.6 on the virtual network, with explicit integer capacity. -/
theorem route_local {S : V → Bool} {f k : Nat}
    (hr : Router phys virt S links k R c)
    (hf : ∀ v, load phys F v ≤ f) (hk : f * d ≤ k) :
    ∃ p, Routes phys virt (restrictTo phys S F) links d R c p := by
  let D := restrictTo phys S F
  have hsup : ∀ e ∈ copies d D, inside S (phys e) = true := by
    intro e he
    obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp he
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht
    exact (List.mem_filter.mp ha).2
  have hcap : ∀ v, load phys (copies d D) v ≤ k := by
    intro v
    unfold load
    rw [copy_mass]
    exact Nat.le_trans (Nat.mul_le_mul_right d
      (Nat.le_trans (filter_mass F _ _) (hf v))) hk
  obtain ⟨p, hp, hdem, hc⟩ := hr _ hsup hcap
  refine ⟨p, hp, ?_, hc⟩
  intro e he
  apply Nat.le_trans _ (hdem e)
  rw [copy_mass]
  have h1 : 1 ≤ mass D (hit e) := by simpa [hit] using summand (xs := D) he (hit e)
  simpa using Nat.mul_le_mul_right d h1
end Local


omit [DecidableEq E] [DecidableEq A] in
theorem one_owner {js : List J} (hn : js.Nodup) {j : J} {w : J → Nat}
    (hw : ∀ i ∈ js, w i ≤ c) (hz : ∀ i ∈ js, j ≠ i → w i = 0) :
    mass js w ≤ c := by
  induction js with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    rw [mcons]
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hn
    by_cases hi : j = i
    · subst i
      have h0 : mass is w ≤ mass is (fun _ => 0) :=
        mono (fun k hk => Nat.le_of_eq (hz k (by simp [hk]) (by
          intro he
          exact hnot (he ▸ hk : j ∈ is))))
      rw [mconst, Nat.mul_zero] at h0
      have h := hw j (by simp)
      omega
    · rw [hz i (by simp) hi, Nat.zero_add]
      exact ih htail (fun k hk => hw k (by simp [hk])) (fun k hk => hz k (by simp [hk]))

variable {js : List J} {S : J → V → Bool} {B : J → List A} {owner : A → J}

theorem combine {plans : J → Plan E A}
    (hn : js.Nodup) (htag : ∀ j ∈ js, ∀ a ∈ B j, owner a = j)
    (hcov : ∀ e ∈ F, ∃ j ∈ js, inside (S j) (phys e) = true)
    (hr : ∀ j ∈ js, Routes phys virt (restrictTo phys (S j) F) (B j) d R c (plans j)) :
    Routes phys virt F (js.flatMap B) d R c (js.flatMap plans) := by
  refine ⟨?_, ?_, ?_⟩
  · intro job h
    obtain ⟨j, hj, hjob⟩ := List.mem_flatMap.mp h
    obtain ⟨ht, hl, hs⟩ := (hr j hj).1 job hjob
    exact ⟨ht, hl, fun a ha => List.mem_flatMap.mpr ⟨j, hj, hs a ha⟩⟩
  · intro e he
    obtain ⟨j, hj, hinside⟩ := hcov e he
    rw [mjoin]
    exact Nat.le_trans ((hr j hj).2.1 e (List.mem_filter.mpr ⟨he, hinside⟩)) (summand hj (fun x => mass (plans x) (fun job => hit e job.1)))
  · intro a
    have hEq : used (js.flatMap plans) = js.flatMap (fun j => used (plans j)) :=
      List.flatMap_assoc
    rw [hEq, mjoin]
    refine one_owner hn (j := owner a) (fun j hj => (hr j hj).2.2 a) ?_
    intro j hj hne
    apply Nat.eq_zero_of_le_zero
    calc
      _ ≤ mass (used (plans j)) (fun _ => 0) := by
        apply mono
        intro x hx
        obtain ⟨job, hjob, hx⟩ := List.mem_flatMap.mp hx
        have ht := htag j hj x (((hr j hj).1 job hjob).2.2 x hx)
        have hxa : x ≠ a := fun e => hne (e ▸ ht)
        simp [hit, hxa]
      _ = 0 := by simp [mconst]


variable [DecidableEq V]

def present (S : V → Bool) (v : V) : Nat := if S v then 1 else 0

/- The only use of overlap is budgeting the demand *before* physical routing. -/
omit [DecidableEq A] [DecidableEq E] in
theorem budget {q r : Nat}
    (hover : ∀ v, mass js (fun j => present (S j) v) ≤ q)
    (hdeg : ∀ j ∈ js, ∀ v, load virt (B j) v ≤ present (S j) v * r)
    (v : V) : load virt (js.flatMap B) v ≤ q * r := by
  unfold load
  rw [mjoin]
  exact Nat.le_trans (mono (fun j hj => hdeg j hj v))
    (by rw [mscale]; exact Nat.mul_le_mul_right r (hover v))

omit [DecidableEq A] [DecidableEq E] in
theorem supply_bound {vs : List V} {W : Nat}
    (hv : ∀ v, v ∈ vs) (hb : ∀ v, load virt links v ≤ W) :
    links.length ≤ vs.length * W := by
  calc
    links.length = mass links (fun _ => 1) := by simp [mconst]
    _ ≤ mass links (fun a => mass vs (fun v => incident virt v a)) := by
      apply mono
      intro a _
      simpa [incident] using summand (hv (virt a).1) (fun v => incident virt v a)
    _ = mass vs (fun v => load virt links v) := swapMass links vs (fun a v => incident virt v a)
    _ ≤ mass vs (fun _ => W) := mono (fun v _ => hb v)
    _ = _ := mconst _ _

/-- Integral h-local routing assumption. Each virtual edge has its own name. -/
def HostRouter [DecidableEq E] [DecidableEq V] (phys : E → V × V)
    (virt : A → V × V) (G : List E) (h W L C : Nat) : Prop :=
  ∀ D : List A, D.Nodup → (∀ a ∈ D, AtMost phys G h (virt a)) →
    (∀ v, load virt D v ≤ W) → ∃ b, Embeds virt phys D G L C b

structure Cover (phys : E → V × V) (virt : A → V × V)
    (G : List E) (js : List J) (S : J → V → Bool) (B : J → List A) (owner : A → J)
    (q r h k R c : Nat) : Prop where
  distinct : js.Nodup
  tagged : ∀ j ∈ js, ∀ a ∈ B j, owner a = j
  unique : (js.flatMap B).Nodup
  covers : ∀ e ∈ G, ∃ j ∈ js, inside (S j) (phys e) = true
  short : ∀ j ∈ js, ∀ a ∈ B j, AtMost phys G h (virt a)
  overlap : ∀ v, mass js (fun j => present (S j) v) ≤ q
  degree : ∀ j ∈ js, ∀ v, load virt (B j) v ≤ present (S j) v * r
  routers : ∀ j ∈ js, Router phys virt (S j) (B j) k R c

variable {vs : List V} {q r h k f W : Nat}

theorem route_cover (cov : Cover phys virt G js S B owner q r h k R c)
    (hf : ∀ v, load phys F v ≤ f) (hk : f*d ≤ k) (hs : ∀ e ∈ F, e ∈ G) :
    ∃ p, Routes phys virt F (js.flatMap B) d R c p := by
  classical
  have choosePlans : ∀ j, ∃ plan, j ∈ js →
      Routes phys virt (restrictTo phys (S j) F) (B j) d R c plan := by
    intro j
    by_cases hj : j ∈ js
    · obtain ⟨plan, hp⟩ := route_local (cov.routers j hj) hf hk
      exact ⟨plan, fun _ => hp⟩
    · exact ⟨[], fun h' => False.elim (hj h')⟩
  obtain ⟨plans, hplans⟩ := Classical.skolem.mp choosePlans
  exact ⟨_, combine cov.distinct cov.tagged (fun e he => cov.covers e (hs e he)) hplans⟩

/-- Corrected finite §5.3 routing conclusion. Fix a single sparse subgraph
before quantifying over all bounded-degree fault sets of the residual graph. -/
theorem joint_embedding (hv : ∀ v, v ∈ vs)
    (cov : Cover phys virt G js S B owner q r h k R c)
    (host : HostRouter phys virt G h W L C)
    (hw : q*r ≤ W) (hk : f*d ≤ k) :
    ∃ H : List E, (∀ e ∈ H, e ∈ G) ∧ H.length ≤ vs.length * (q*r) * L ∧
      ∀ F : List E, (∀ e ∈ F, e ∈ G) → (∀ v, load phys F v ≤ f) →
        ∃ p, Routes phys phys F H d (R*L) (C*c) p := by
  have hb := budget cov.overlap cov.degree
  have hshort : ∀ a ∈ js.flatMap B, AtMost phys G h (virt a) := by
    intro a ha
    obtain ⟨j, hj, ha⟩ := List.mem_flatMap.mp ha
    exact cov.short j hj a ha
  obtain ⟨b, he⟩ := host _ cov.unique hshort (fun v => Nat.le_trans (hb v) hw)
  refine ⟨(js.flatMap B).flatMap b, ?_, ?_, ?_⟩
  · intro e h'
    obtain ⟨a, ha, h'⟩ := List.mem_flatMap.mp h'
    exact (he.1 a ha).2.2 e h'
  · exact Nat.le_trans (length_budget (fun a ha => (he.1 a ha).2.1))
      (Nat.mul_le_mul_right L (supply_bound hv hb))
  · intro F hs hf
    obtain ⟨p, hp⟩ := route_cover cov hf hk hs
    exact ⟨_, lift_routes he hp⟩


section Transfer
omit [DecidableEq A] [DecidableEq V]
variable {H : List E} {ell : Nat}

omit [DecidableEq E] in
theorem substitute {x y : V} {path : List E} (ht : Trail phys x y path)
    (he : ∀ e ∈ path, AtMost phys H ell (phys e)) :
    AtMost phys H (path.length * ell) (x,y) := by
  induction ht with
  | stay v => exact ⟨[], .stay v, Nat.zero_le _, by simp⟩
  | step a => simpa using he a (by simp)
  | flip _ ih =>
    obtain ⟨w, wt, wl, ws⟩ := ih he
    exact ⟨w, .flip wt, wl, ws⟩
  | join _ _ ih ij =>
    obtain ⟨w, wt, wl, ws⟩ := ih (fun e h' => he e (by simp [h']))
    obtain ⟨z, zt, zl, zs⟩ := ij (fun e h' => he e (by simp [h']))
    refine ⟨w ++ z, .join wt zt, ?_, ?_⟩
    · rw [List.length_append, List.length_append, Nat.add_mul]
      exact Nat.add_le_add wl zl
    · intro e he'
      exact (List.mem_append.mp he').elim (ws e) (zs e)

omit [DecidableEq E] in
theorem substitute_bound {pair : V × V} {path : List E}
    (ht : Connects phys G L pair path)
    (he : ∀ e ∈ path, AtMost phys H ell (phys e)) :
    AtMost phys H (L * ell) pair := by
  obtain ⟨w, wt, wl, ws⟩ := substitute ht.1 he
  exact ⟨w, wt, Nat.le_trans wl (Nat.mul_le_mul_right ell ht.2.1), ws⟩

def avoid (H F : List E) := H.filter fun e => decide (e ∉ F)

theorem avoid_iff {e : E} : e ∈ avoid H F ↔ e ∈ H ∧ e ∉ F := by
  simp [avoid]

omit [DecidableEq E] in
theorem single_edge {e : E} (he : e ∈ H) (hl : 1 ≤ ell) :
    AtMost phys H ell (phys e) := by
  exact ⟨[e], .step e, hl, by simpa⟩

theorem route_short {p : Plan E E} {e : E} (hp : Routes phys phys F H d R c p)
    (hd : 1 ≤ d) (he : e ∈ F) : AtMost phys H R (phys e) := by
  classical
  apply Classical.byContradiction
  intro hn
  have hz : mass p (fun job => hit e job.1) ≤ mass p (fun _ => 0) := by
    apply mono
    intro job hj
    have hne : job.1 ≠ e := by
      intro eq
      exact hn ⟨job.2, eq ▸ hp.1 job hj⟩
    simp [hit, hne]
  rw [mconst, Nat.mul_zero] at hz
  exact Nat.not_succ_le_zero 0 (Nat.le_trans hd (Nat.le_trans (hp.2.1 e he) hz))

/-- The improved rigidity premise needed at the *sparse output*. -/
def Rigidity (phys : E → V × V) (d R c ell : Nat) : Prop :=
  ∀ (H F : List E), F.Nodup → (∀ e ∈ F, e ∈ H) →
    (∃ p, Routes phys phys F H d R c p) →
    ∀ e ∈ F, AtMost phys (avoid H F) ell (phys e)
end Transfer

def FaultSpanner (phys : E → V × V) (G H : List E) (f stretch : Nat) : Prop :=
  (∀ e ∈ H, e ∈ G) ∧
  ∀ F : List E, F.Nodup → (∀ v, load phys F v ≤ f) →
  ∀ (x y : V) (t : Nat), AtMost phys (avoid G F) t (x,y) →
    AtMost phys (avoid H F) (t * stretch) (x,y)

section Final
omit [DecidableEq A]
variable {ell : Nat} {H : List E}

theorem fault_transfer (hf : 1 ≤ f) (hd : 1 ≤ d) (hell : 1 ≤ ell)
    (hsub : ∀ e ∈ H, e ∈ G)
    (routes : ∀ D : List E, (∀ e ∈ D, e ∈ G) → (∀ v, load phys D v ≤ f) →
      ∃ p, Routes phys phys D H d R c p)
    (rigid : Rigidity phys d R c ell) :
    FaultSpanner phys G H f (R*ell) := by
  refine ⟨hsub, ?_⟩
  intro faults hn hb x y t hw
  let bad := faults.filter fun e => decide (e ∈ H)
  have hbad : ∀ e ∈ bad, e ∈ H := fun e he => of_decide_eq_true (List.mem_filter.mp he).2
  have hload : ∀ v, load phys bad v ≤ f := fun v =>
    Nat.le_trans (filter_mass faults _ _) (hb v)
  have hrepair := rigid H bad (hn.filter _) hbad
    (routes bad (fun e he => hsub e (hbad e he)) hload)
  have heq : avoid H bad = avoid H faults := by
    unfold avoid
    apply List.filter_congr
    intro e he
    simp [bad, he]
  rw [heq] at hrepair
  have hall : ∀ e ∈ H, AtMost phys (avoid H faults) ell (phys e) := by
    intro e he
    by_cases h : e ∈ faults
    · exact hrepair e (List.mem_filter.mpr ⟨h, decide_eq_true he⟩)
    · exact single_edge (avoid_iff.mpr ⟨he,h⟩) hell
  obtain ⟨w, hw⟩ := hw
  apply substitute_bound hw
  intro e he
  have hG := (avoid_iff.mp (hw.2.2 e he)).1
  have hsingle : ∀ v, load phys [e] v ≤ f := by
    intro v
    simp only [load, mcons, mnil, Nat.add_zero, incident]
    split <;> omega
  obtain ⟨p, hp⟩ := routes [e] (by simpa) hsingle
  obtain ⟨w', hw'⟩ := route_short hp hd (show e ∈ [e] by simp)
  exact substitute_bound hw' (fun a ha => hall a (hw'.2.2 a ha))
end Final


section Outer
omit [DecidableEq A]
variable {H : List E} {stretch : Nat}

theorem append_kept (K : List E) (good : FaultSpanner phys G H f stretch)
    (hpos : 1 ≤ stretch) :
    FaultSpanner phys (K ++ G) (K ++ H) f stretch := by
  refine ⟨fun e he => List.mem_append.mpr ((List.mem_append.mp he).imp id (good.1 e)), ?_⟩
  intro F hn hf x y t ht
  obtain ⟨w, hw⟩ := ht
  apply substitute_bound hw
  intro a ha
  obtain ⟨ha', hnf⟩ := avoid_iff.mp (hw.2.2 a ha)
  rcases List.mem_append.mp ha' with hK | hG
  · exact single_edge (avoid_iff.mpr ⟨List.mem_append.mpr (.inl hK), hnf⟩) hpos
  · have hs := good.2 F hn hf (phys a).1 (phys a).2 1
      (single_edge (avoid_iff.mpr ⟨hG, hnf⟩) (Nat.le_refl _))
    rw [Nat.one_mul] at hs
    obtain ⟨p, ht, hl, hp⟩ := hs
    refine ⟨p, ht, hl, ?_⟩
    intro e he
    obtain ⟨hH, hnF⟩ := avoid_iff.mp (hp e he)
    exact avoid_iff.mpr ⟨List.mem_append.mpr (.inr hH), hnF⟩
end Outer

/-- Finite replacement for the transfer in informal Theorem 1.14.
K stores every removed edge, including the degree-pruning and decomposition cuts. -/
theorem conditional_transfer (K : List E) (hv : ∀ v, v ∈ vs)
    (cov : Cover phys virt G js S B owner q r h k R c)
    (host : HostRouter phys virt G h W L C)
    (hw : q*r ≤ W) (hk : f*d ≤ k)
    (hf : 1 ≤ f) (hd : 1 ≤ d) (hRL : 1 ≤ R*L)
    {ell : Nat} (hell : 1 ≤ ell)
    (rigid : Rigidity phys d (R*L) (C*c) ell) :
    ∃ H : List E, H.length ≤ K.length + vs.length * (q*r) * L ∧
      FaultSpanner phys (K ++ G) H f (R*L*ell) := by
  obtain ⟨H, hs, hl, hr⟩ := joint_embedding hv cov host hw hk
  refine ⟨K ++ H, ?_, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add_left hl _
  · exact append_kept K (fault_transfer hf hd hell hs hr rigid)
      (Nat.le_trans (by decide : 1 ≤ 1*1) (Nat.mul_le_mul hRL hell))


section Peel
omit [DecidableEq A] [DecidableEq V]
variable {H : List E} {pE : Plan E E}

/-- Faults still lacking a sufficiently short repair in the final surviving graph. -/
noncomputable def pending (phys : E → V × V) (H F : List E) (T : Nat) : List E := by
  classical
  exact F.filter (fun e => decide (¬AtMost phys (avoid H F) T (phys e)))

theorem pending_iff {e : E} {T : Nat} :
    e ∈ pending phys H F T ↔ e ∈ F ∧ ¬AtMost phys (avoid H F) T (phys e) := by
  classical
  simp [pending]

theorem blocked {T : Nat} (hT : 1 ≤ T)
    (hp : Routes phys phys F H d R c pE) {job : E × List E} (hj : job ∈ pE)
    (hbad : job.1 ∈ pending phys H F (R*T)) :
    ∃ a ∈ job.2, a ∈ pending phys H F T := by
  apply Classical.byContradiction
  intro none
  apply (pending_iff.mp hbad).2
  apply substitute_bound (hp.1 job hj)
  intro a ha
  by_cases hf : a ∈ F
  · exact Classical.byContradiction (fun no =>
      none ⟨a, ha, pending_iff.mpr ⟨hf, no⟩⟩)
  · exact single_edge (avoid_iff.mpr ⟨(hp.1 job hj).2.2 a ha, hf⟩) hT

theorem peeling_step {T : Nat} (hT : 1 ≤ T) (hn : F.Nodup)
    (hp : Routes phys phys F H d R c pE) :
    (pending phys H F (R*T)).length * d ≤ (pending phys H F T).length * c := by
  let new := pending phys H F (R*T)
  let old := pending phys H F T
  have hnew : new.Nodup := hn.filter _
  let src := fun (job : E × List E) (e : E) => hit e job.1
  let dst := fun (job : E × List E) (a : E) => mass job.2 (hit a)
  have hcharge : ∀ job ∈ pE, mass new (src job) ≤ mass old (dst job) := by
    intro job hj
    have gone : ∀ i ∈ new, job.1 ≠ i → src job i = 0 := by
      intro i _ hne
      simp [src, hit, hne]
    by_cases h : job.1 ∈ new
    · obtain ⟨a, ha, hb⟩ := blocked hT hp hj h
      have h1 : mass new (src job) ≤ 1 := one_owner hnew (fun i _ => by
        simp only [src, hit]; split <;> decide) gone
      have h2 : 1 ≤ dst job a := by simpa [dst, hit] using summand ha (hit a)
      exact Nat.le_trans h1 (Nat.le_trans h2 (summand hb (dst job)))
    · have h0 : mass new (src job) ≤ 0 :=
        one_owner hnew (fun i hi => Nat.le_of_eq (gone i hi (by
          intro eq; exact h (eq ▸ hi)))) gone
      exact Nat.le_trans h0 (Nat.zero_le _)
  calc
    _ = mass new (fun _ => d) := (mconst _ _).symm
    _ ≤ mass new (fun e => mass pE (fun job => src job e)) :=
      mono (fun e he => hp.2.1 e (pending_iff.mp he).1)
    _ = mass pE (fun job => mass new (src job)) := (swapMass pE new src).symm
    _ ≤ mass pE (fun job => mass old (dst job)) := mono hcharge
    _ = mass old (fun a => mass pE (fun job => dst job a)) := swapMass pE old dst
    _ ≤ mass old (fun _ => c) := by
      apply mono
      intro a _
      have h := hp.2.2 a
      unfold used at h
      rw [mjoin] at h
      exact h
    _ = _ := mconst _ _

theorem peeling_bound (hR : 1 ≤ R) (hn : F.Nodup)
    (hp : Routes phys phys F H d R c pE) (i : Nat) :
    (pending phys H F (R^i)).length * d^i ≤ F.length * c^i := by
  induction i with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one]
    exact List.length_filter_le _ _
  | succ i ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (R^i) R]
    have hi := peeling_step (T := R^i) (Nat.pow_pos hR) hn hp
    rw [Nat.mul_comm (d^i) d, ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right (d^i) hi)
    rw [Nat.mul_right_comm _ c, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right c ih

/-- Strict finite stopping criterion. This does not require dividing by log(d/c). -/
theorem finite_rigidity {i M : Nat}
    (hsize : ∀ D : List E, D.Nodup → D.length ≤ M)
    (hR : 1 ≤ R) (stop : M * c^i < d^i) :
    Rigidity phys d R c (R^i) := by
  intro H F hn _ hr e he
  obtain ⟨pE, hp⟩ := hr
  apply Classical.byContradiction
  intro no
  have hpos := List.length_pos_of_mem
    (pending_iff.mpr ⟨he, no⟩)
  have low : d^i ≤ (pending phys H F (R^i)).length * d^i := by
    simpa using Nat.mul_le_mul_right (d^i) hpos
  exact Nat.not_le_of_lt stop (Nat.le_trans low (Nat.le_trans (peeling_bound hR hn hp i)
    (Nat.mul_le_mul_right _ (hsize F hn))))
end Peel


section Finite
omit [DecidableEq A] [DecidableEq E]

/-- For simple graphs one may give each edge a fixed ordering of its endpoints. -/
theorem simple_size (hv : ∀ v, v ∈ vs) (inj : ∀ e e', phys e = phys e' → e = e')
    (D : List E) (hn : D.Nodup) : D.length ≤ vs.length * vs.length := by
  classical
  let pairs := vs.flatMap fun u => vs.map (fun v => (u,v))
  have hsup : ∀ x ∈ D.map phys, x ∈ pairs := by
    intro x _
    exact List.mem_flatMap.mpr ⟨x.1, hv _, List.mem_map.mpr ⟨x.2, hv _, rfl⟩⟩
  have hcap : ∀ x, mass (D.map phys) (hit x) ≤ 1 := by
    intro x
    by_cases h : x ∈ D.map phys
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
      have hc : mass D (fun a => hit (phys e) (phys a)) ≤ 1 := by
        refine one_owner hn (j := e) (fun a _ => ?_) ?_
        · unfold hit; split <;> decide
        · intro a _ hne
          have ne : phys a ≠ phys e := fun he => hne (inj _ _ he).symm
          simp [hit, ne]
      simpa [mass, Function.comp_def] using hc
    · have hz : mass (D.map phys) (hit x) ≤ mass (D.map phys) (fun _ => 0) := by
        apply mono
        intro y hy
        have hne : y ≠ x := fun he => h (he ▸ hy)
        simp [hit, hne]
      rw [mconst, Nat.mul_zero] at hz
      omega
  have hcount := charge hsup hcap (fun _ => 1)
  rw [mconst, mconst, List.length_map, Nat.mul_one, Nat.mul_one, Nat.mul_one] at hcount
  exact Nat.le_trans hcount (length_budget (fun u _ => by simp))

omit [DecidableEq V] in
theorem stopping {n m t a : Nat} (hm : 1 < m) (ha : 0 < a)
    (hn : n ≤ m^(20*t)) :
    n*n * a^(40*t+1) < (m*a)^(40*t+1) := by
  rw [Nat.mul_pow]
  apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos ha)
  have h := Nat.mul_le_mul hn hn
  rw [← Nat.pow_add, show 20*t+20*t = 40*t by omega] at h
  apply Nat.lt_of_le_of_lt h
  rw [Nat.pow_succ]
  have hpos : 0 < m^(40*t) := Nat.pow_pos (by omega)
  simpa using Nat.mul_lt_mul_of_pos_left hm hpos
end Finite

/-- Explicit integer parameter version. The demand per fault is m times
the composed congestion. No improved rigidity assumption is used. -/
theorem finite_transfer (K : List E) (hv : ∀ v, v ∈ vs)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (cov : Cover phys virt G js S B owner q r h k R c)
    (host : HostRouter phys virt G h W L C)
    (hw : q*r ≤ W) {m t : Nat} (hm : 1 < m) (hn : vs.length ≤ m^(20*t))
    (hk : f*(m*(C*c)) ≤ k)
    (hf : 1 ≤ f) (hC : 0 < C*c) (hRL : 1 ≤ R*L) :
    ∃ H : List E, H.length ≤ K.length + vs.length * (q*r) * L ∧
      FaultSpanner phys (K ++ G) H f ((R*L)^(40*t+2)) := by
  have rigid := finite_rigidity (phys := phys) (simple_size hv inj) hRL (stopping hm hC hn)
  rw [Nat.pow_succ, Nat.mul_comm _ (R*L)]
  exact conditional_transfer K hv cov host hw hk hf (Nat.mul_pos (by omega) hC) hRL
    (Nat.pow_pos hRL) rigid

end JointCover


namespace JointCover
section Cut
variable {V E : Type} {phys : E → V × V} {d R c : Nat} {H F cut : List E}
    {p : Plan E E} {side : V → Bool}

def crosses (side : V → Bool) (uv : V × V) := side uv.1 ≠ side uv.2

theorem crosses_trail {x y : V} {w : List E} (ht : Trail phys x y w)
    (h : side x ≠ side y) : ∃ e ∈ w, crosses side (phys e) := by
  induction ht with
  | stay _ => exact False.elim (h rfl)
  | step a => exact ⟨a, by simp, h⟩
  | flip _ ih => exact ih (Ne.symm h)
  | @join x y z w v _ _ ih ij =>
    by_cases eq : side x = side y
    · obtain ⟨e, he, hc⟩ := ij (fun eq' => h (eq.trans eq'))
      exact ⟨e, List.mem_append.mpr (.inr he), hc⟩
    · obtain ⟨e, he, hc⟩ := ih eq
      exact ⟨e, List.mem_append.mpr (.inl he), hc⟩

/-- A necessary cut bound independent of the joint construction. -/
theorem cut_bound [DecidableEq E] (hp : Routes phys phys F H d R c p) (hn : F.Nodup)
    (hcross : ∀ e ∈ F, crosses side (phys e))
    (hcut : ∀ a ∈ H, crosses side (phys a) → a ∈ cut) :
    F.length * d ≤ cut.length * c := by
  let src := fun (job : E × List E) (e : E) => hit e job.1
  let dst := fun (job : E × List E) (a : E) => mass job.2 (hit a)
  have hc : ∀ job ∈ p, mass F (src job) ≤ mass cut (dst job) := by
    intro job hj
    refine one_owner hn (j := job.1) ?_ ?_
    · intro e he
      by_cases h : job.1 = e
      · subst e
        have ht := hp.1 job hj
        obtain ⟨a, ha, ca⟩ := crosses_trail ht.1 (hcross _ he)
        apply Nat.le_trans _ (summand (hcut a (ht.2.2 a ha) ca) (dst job))
        simpa [src, dst, hit] using summand ha (hit a)
      · simp [src, hit, h]
    · intro e _ h
      simp [src, hit, h]
  calc
    _ = mass F (fun _ => d) := (mconst _ _).symm
    _ ≤ mass F (fun e => mass p (fun j => src j e)) := mono hp.2.1
    _ = mass p (fun job => mass F (src job)) := (swapMass p F src).symm
    _ ≤ mass p (fun job => mass cut (dst job)) := mono hc
    _ = mass cut (fun a => mass p (fun j => dst j a)) := swapMass p cut dst
    _ ≤ mass cut (fun _ => c) := by
      apply mono
      intro a _
      have h := hp.2.2 a
      unfold used at h
      rw [mjoin] at h
      exact h
    _ = _ := mconst _ _

theorem test_cut [DecidableEq E] (hn : F.Nodup)
    (hcross : ∀ e ∈ F, crosses side (phys e))
    (hcut : ∀ a ∈ H, crosses side (phys a) → a ∈ cut)
    (hF : F.length = 65536) (hK : cut.length ≤ 81920) (hd : 16 ≤ d) :
    ¬ Routes phys phys F H d R 12 p := by
  intro hp
  have hlo := Nat.mul_le_mul_left F.length hd
  have hup := Nat.mul_le_mul_right 12 hK
  have h := Nat.le_trans hlo (Nat.le_trans (cut_bound hp hn hcross hcut) hup)
  rw [hF] at h
  exact (by decide : ¬(65536 * 16 ≤ 81920 * 12)) h
end Cut
end JointCover

