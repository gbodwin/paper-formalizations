prelude
import Match
import Init.Data.List.Nat.Pairwise

/-! One-hop degree routing on port graphs. A demand consists of clique requests
with a witnessing bag, plus matching requests in canonical orientation. -/
namespace Ports
open JointCover Fabric Host Transfer Traces SparseHost
variable {X V E : Type} [DecidableEq E] {F : List E} {gs : List (Gap E)}
    {p : Code E} {d C L ell M : Nat}

theorem fiber [DecidableEq V] (atV : Bool → X → V)
    {js : List (X × Nat)} (h : Palette.Proper atV js)
    (hb : ∀ j ∈ js, j.2 < 6*d) (s : Bool) (v : V) (r : Nat) (hd : 0 < d) :
    mass js (fun j => hit (v,r) (atV s j.1,j.2 % d)) ≤ 6 := by
  let w := fun (i : Nat) (j : X × Nat) => hit (v,r+d*i) (atV s j.1,j.2)
  have hn : (js.map (fun j => (atV s j.1,j.2))).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ (h s)
    intro a b he eq
    exact he (Prod.mk.inj eq).1 (Prod.mk.inj eq).2
  calc
    _ ≤ mass js (fun j => mass (List.range 6) (fun i => w i j)) := by
      apply mono
      intro j hj
      have hi : j.2 / d < 6 := (Nat.div_lt_iff_lt_mul hd).mpr (hb j hj)
      apply Nat.le_trans _ (summand (List.mem_range.mpr hi) _)
      unfold hit w
      split
      next he =>
        obtain ⟨he,hr⟩ := Prod.mk.inj he
        simp [hit,he,← hr,Nat.mod_add_div]
      next => exact Nat.zero_le _
    _ = mass (List.range 6) (fun i => mass js (w i)) := (swapMass _ _ w).symm
    _ ≤ mass (List.range 6) (fun _ => 1) := by
      apply mono
      intro i _
      have h' := oneHit hn (v,r+d*i)
      rw [mapMass] at h'
      exact h'
    _ = 6 := by simp [mconst]

abbrev Request (E : Type) := Pin E × Arc E
def arm (s : Bool) (a : Request E) := if s then a.2.2 else a.2.1

def Hub (gs : List (Gap E)) (t : Pin E) (i : Nat) : Node E :=
  if h : i < (bag gs t).length then (bag gs t)[i] else .inl t

def options : Node E → List (Pin E)
  | .inl t => [t]
  | .inr z => [z.1.1,z.1.2]

theorem choices {v : Node E} {t : Pin E} (h : v ∈ bag gs t) : t ∈ options v := by
  cases v with
  | inl a => simp [options,← mem_center.mp h]
  | inr z =>
    rcases (mem_port.mp h).2 with h1|h1 <;> simp [options,← h1]

def Via (gs : List (Gap E)) (d : Nat) (a : Request E × Nat) :=
  Hub gs a.1.1 (a.2%d)

def hop (gs : List (Gap E)) (d : Nat) (s : Bool) (a : Request E × Nat) : Arc E :=
  (arm s a.1, Via gs d a)

def Legal (F : List E) (gs : List (Gap E)) (a : Request E) :=
  a.1.1 ∈ F ∧ ∀ s, arm s a ∈ bag gs a.1

theorem arm_budget {js : List (Request E × Nat)} (hd : 0 < d)
    (hp : Palette.Proper arm js) (hb : ∀ a ∈ js, a.2 < 6*d)
    (hl : ∀ a ∈ js, Legal F gs a.1)
    (hw : ∀ t : Pin E, t.1 ∈ F → d ≤ (bag gs t).length)
    (s : Bool) (e : Arc E) : mass js (fun a => hit e (hop gs d s a)) ≤ 12 := by
  classical
  let pos := fun (t : Pin E) => (bag gs t).idxOf e.2
  let cost := fun (t : Pin E) (a : Request E × Nat) =>
    hit (e.1,pos t) (arm s a.1,a.2%d)
  calc
    _ ≤ mass js (fun a => mass (options e.1) (fun t => cost t a)) := by
      apply mono
      intro a ha
      unfold hit
      split
      next h =>
        have hh : arm s a.1 = e.1 := congrArg Prod.fst h
        have hi : a.2%d < (bag gs a.1.1).length := Nat.lt_of_lt_of_le (Nat.mod_lt _ hd)
          (hw _ (hl a ha).1)
        have he : (bag gs a.1.1)[a.2%d] = e.2 := by
          have hq : Hub gs a.1.1 (a.2%d) = e.2 := congrArg Prod.snd h
          simpa [Hub,hi] using hq
        have hpos : pos a.1.1 = a.2%d := by
          unfold pos
          rw [← he]
          exact (bag_unique _ _).idxOf_getElem _ hi
        have hm : a.1.1 ∈ options e.1 := hh ▸ choices ((hl a ha).2 s)
        simpa [cost,hit,hh,hpos] using summand hm (fun t => cost t a)
      next => exact Nat.zero_le _
    _ = mass (options e.1) (fun t => mass js (cost t)) := (swapMass _ _ cost).symm
    _ ≤ mass (options e.1) (fun _ => 6) := mono (fun t _ => fiber arm hp hb s e.1 (pos t) hd)
    _ ≤ 12 := by rw [mconst]; cases e.1 <;> simp [options]

def Served (F : List E) (gs : List (Gap E)) (D : List X) (endpts : X → Arc E)
    (len cap : Nat) : Prop :=
  ∃ plan : Plan X (Arc E), plan.map Prod.fst = D ∧
    (∀ a ∈ plan, Good gs F (endpts a.1).1 (endpts a.1).2 a.2 ∧ a.2.length ≤ len) ∧
    ∀ e, mass (used plan) (hit e) ≤ cap

theorem bag_routes (hd : 0 < d)
    (hw : ∀ t : Pin E, t.1 ∈ F → d ≤ (bag gs t).length)
    (D : List (Request E)) (hl : ∀ a ∈ D, Legal F gs a)
    (hc : ∀ s v, mass D (fun a => hit v (arm s a)) ≤ 6*d) :
    Served F gs D Prod.snd 2 24 := by
  obtain ⟨js,hj,hp,hb⟩ := Palette.color arm D hc
  have hv : ∀ a ∈ js, Legal F gs a.1 := fun a ha =>
    hl _ (hj ▸ List.mem_map_of_mem (f := Prod.fst) ha)
  refine ⟨js.map (fun a => (a.1,[hop gs d false a,hop gs d true a])),?_,?_,?_⟩
  · simpa [Function.comp_def] using hj
  · intro job hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    obtain ⟨ht,hx⟩ := hv a ha
    have hy : Via gs d a ∈ bag gs a.1.1 := by
      unfold Via Hub
      split
      · exact List.getElem_mem _
      · exact mem_center.mpr rfl
    have left := within ht (hx false) hy
    have right := within ht (hx true) hy
    exact ⟨glue left ⟨.flip right.1,right.2⟩,Nat.le_refl _⟩
  · intro e
    unfold used
    rw [mjoin,mapMass]
    simp only [mcons,mnil,Nat.add_zero]
    rw [mplus]
    exact Nat.add_le_add (arm_budget hd hp hb hv hw false e)
      (arm_budget hd hp hb hv hw true e)

def pair (e : E) : Arc E := (.inl (e,false),.inl (e,true))

theorem match_routes (hd : 0 < d) (hn : F.Nodup) (h : Valid F d L C p)
    (D : List E) (hs : D ⊆ F) (hc : ∀ e, mass D (hit e) ≤ 6*d) :
    Served F (graph F d p) D pair (3*L+2) ((2+C)*6) := by
  let pick := fun (_ : Bool) (e : E) => e
  obtain ⟨js,hj,hp,hb⟩ := Palette.color pick D (b := 6*d) (fun _ v => hc v)
  let name := fun a : E × Nat => (a.1,a.2%d)
  have sub : ∀ j ∈ js.map name, j ∈ names F d := by
    intro j h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    have hm := hs (hj ▸ List.mem_map_of_mem (f := Prod.fst) ha)
    exact List.mem_flatMap.mpr ⟨a.1,hm,List.mem_map.mpr
      ⟨a.2%d,List.mem_range.mpr (Nat.mod_lt _ hd),rfl⟩⟩
  have lim (j : Job E) : mass (js.map name) (hit j) ≤ 6 := by
    rw [mapMass]
    exact fiber pick hp hb false j.1 j.2 hd
  obtain ⟨r,hr,hq⟩ := paths hn h
  refine ⟨js.map (fun a => (a.1,r (name a))),?_,?_,?_⟩
  · simpa [Function.comp_def] using hj
  · intro job hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact hr _ (sub _ (List.mem_map_of_mem ha))
  · intro e
    have h' := charge sub lim (fun j => mass (r j) (hit e))
    rw [mapMass] at h'
    unfold used
    rw [mjoin,mapMass]
    exact Nat.le_trans h' (Nat.mul_le_mul_right 6 (hq e))

/-- One-hop integral routing, with separate classes of requests. Both classes
may run simultaneously. The bounds on the two oriented inventories add. -/
def OneHop (F : List E) (gs : List (Gap E)) (d len cap : Nat) : Prop :=
  (∀ D : List (Request E), (∀ a ∈ D, Legal F gs a) →
    (∀ s v, mass D (fun a => hit v (arm s a)) ≤ 6*d) →
      Served F gs D Prod.snd 2 24) ∧
  (∀ D : List E, D ⊆ F → (∀ e, mass D (hit e) ≤ 6*d) →
      Served F gs D pair len cap)

theorem one_hop (hd : 0 < d) (hn : F.Nodup) (h : Valid F d L C p) :
    OneHop F (graph F d p) d (3*L+2) ((2+C)*6) := by
  refine ⟨bag_routes hd ?_,match_routes hd hn h⟩
  intro t ht
  rw [bag_size]
  exact Nat.le_trans (pin_range hn h ht).1 (Nat.le_succ _)

/-- No trace assumptions. This class is defined by the graph, its degrees and
one-hop routing at a load at least as large as every degree. -/
def DegreeRepair (E : Type) [DecidableEq E] (N d len cap ell : Nat) : Prop :=
  ∀ F : List E, F.Nodup → ∀ gs : List (Gap E),
    (∀ g ∈ gs, g.1.1 ∈ F ∧ g.2.1 ∈ F) →
    Regular F gs N d (6*d) → OneHop F gs d len cap →
    ∀ e ∈ F, ∃ k ≤ ell, Safe gs F (.inl (e,false)) (.inl (e,true)) k

theorem sufficient (hd : 0 < d) (hc : C ≤ d)
    (hr : DegreeRepair E (M*2 + M*d*(L+1)) d (3*L+2) ((2+C)*6) ell) :
    MatchingRepair E M d L C ell := by
  intro F hn _ p h reg
  refine hr F hn _ (fun _ => active h) ⟨reg.1,reg.2.1,?_⟩ (one_hop hd hn h)
  intro v
  obtain ⟨ns,hb,hm⟩ := reg.2.2 v
  exact ⟨ns,by omega,hm⟩

theorem degree_transfer [DecidableEq V] {vs : List V} {f m u : Nat}
    (phys : E → V × V) (input : List E)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (loopless : ∀ e, (phys e).1 ≠ (phys e).2)
    (hm : 1 < m) (hu : 0 < u) (hs : vs.length ≤ m^(20*u))
    (hf : 0 < f) (hpos : 1 ≤ ell)
    (repair : let n := vs.length
              let c := outC n f m u
              let D := outL u
              DegreeRepair E (n*n*2 + n*n*(m*c)*(D+1)) (m*c) (3*D+2) ((2+c)*6) ell) :
    ∃ H, H.length ≤ sparsity vs.length f m u ∧
      FaultSpanner phys input H f (outL u*(ell*outL u)) := by
  have hc := (positive (n := vs.length) (m := m) (f := f) hu).1
  have hm' : 0 < m := by omega
  exact matching_transfer phys input hv hn inj loopless hm hu hs hf hpos
    (sufficient (Nat.mul_pos hm' hc) (Nat.le_mul_of_pos_left _ hm') repair)
end Ports
