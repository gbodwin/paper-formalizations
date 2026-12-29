prelude
import Fabric
import Init.Data.List.Nat.Range
/-! Deterministic virtual graph on each cluster in a rectangular cover. -/
namespace Grid
open JointCover Fabric
variable {V E J X Y : Type} {b t : Nat}

theorem uniqMap {l : List X} (hn : l.Nodup) {f : X → Y}
    (hi : ∀ x y, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨h,ht⟩ := List.nodup_cons.mp hn
    refine List.nodup_cons.mpr ⟨?_,ih ht⟩
    intro hm
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
    exact h (hi _ _ he ▸ hy)

theorem uniqJoin {l : List X} (hn : l.Nodup) {f : X → List Y} (g : Y → X)
    (hu : ∀ x, (f x).Nodup) (hg : ∀ x, ∀ a ∈ f x, g a = x) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨h,ht⟩ := List.nodup_cons.mp hn
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨hu _,ih ht,?_⟩
    intro a ha y hy eq
    obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp hy
    have e := (hg x a ha).symm.trans ((congrArg g eq).trans (hg z y hm))
    exact h (e.symm ▸ hz)

structure Box (V : Type) (b t : Nat) where
  nodes : List V
  digit : Nat → V → Nat
  paint : Nat → V → Nat → V
  distinct : nodes.Nodup
  radix : Nat → Nat
  divides : ∀ i, i < t → radix i ∣ b
  range : ∀ i, i < t → ∀ x ∈ nodes, digit i x < radix i
  closed : ∀ i, i < t → ∀ x ∈ nodes, ∀ c, c < b → paint i x c ∈ nodes
  set : ∀ i, i < t → ∀ x ∈ nodes, ∀ c, c < b → digit i (paint i x c) = c % radix i
  keep : ∀ i, i < t → ∀ x ∈ nodes, ∀ c, c < b →
    ∀ j, j < t → j ≠ i → digit j (paint i x c) = digit j x
  separate : ∀ x ∈ nodes, ∀ y ∈ nodes, (∀ i, i < t → digit i x = digit i y) → x = y

abbrev Wire (J V : Type) := J × Nat × V × Nat

def ends (grid : J → Box V b t) (a : Wire J V) : V × V :=
  (a.2.2.1, (grid a.1).paint a.2.1 a.2.2.1 a.2.2.2)

def port (j : J) (i : Nat) (x : V) (c : Nat) : Wire J V := (j,i,x,c)

variable (grid : J → Box V b t) (j : J)

def layer (i : Nat) : List (Wire J V) :=
  (grid j).nodes.flatMap fun x => (List.range b).map (port j i x)

def wires := (List.range t).flatMap (layer grid j)

theorem mem_layer {a : Wire J V} {i : Nat} (ha : a ∈ layer grid j i) :
    ∃ x ∈ (grid j).nodes, ∃ c, c < b ∧ port j i x c = a := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp ha
  obtain ⟨c,hc,e⟩ := List.mem_map.mp h
  exact ⟨x,hx,c,List.mem_range.mp hc,e⟩

theorem mem_wires {a : Wire J V} (ha : a ∈ wires grid j) :
    ∃ i, i < t ∧ ∃ x ∈ (grid j).nodes, ∃ c, c < b ∧ port j i x c = a := by
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp ha
  exact ⟨i,List.mem_range.mp hi,mem_layer grid j h⟩

theorem layer_unique (i : Nat) : (layer grid j i).Nodup := by
  refine uniqJoin (grid j).distinct (fun a => a.2.2.1) ?_ ?_
  · intro x
    exact uniqMap List.nodup_range (by intro c d e; simpa [port] using e)
  · intro x a ha
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
    rfl

theorem wires_unique : (wires grid j).Nodup := by
  refine uniqJoin List.nodup_range (fun a => a.2.1) (layer_unique grid j) ?_
  intro i a ha
  obtain ⟨x,_,c,_,rfl⟩ := mem_layer grid j ha
  rfl


theorem fiber_bound [DecidableEq X] {l : List X} (hn : l.Nodup) (f : Nat → X)
    (w : X → Nat) (hw : ∀ a ∈ l, w a ≤ 1)
    (hs : ∀ a ∈ l, w a ≠ 0 → ∃ c, c < b ∧ f c = a) :
    mass l w ≤ b := by
  let colors := List.range b
  calc
    _ ≤ mass l (fun a => mass colors (fun i => hit (f i) a)) := by
      apply mono
      intro a ha
      by_cases h : w a = 0
      · simp [h]
      obtain ⟨c,hc,rfl⟩ := hs a ha h
      apply Nat.le_trans (hw _ ha)
      simpa [hit] using summand (xs := colors) (List.mem_range.mpr hc) (fun i => hit (f i) (f c))
    _ = mass colors (fun i => mass l (hit (f i))) := swapMass l colors (fun a i => hit (f i) a)
    _ ≤ mass colors (fun _ => 1) := mono (fun _ _ => oneHit hn _)
    _ = b := by simp [colors,mconst]

variable [DecidableEq J] [DecidableEq V]

theorem incoming {i : Nat} (hi : i < t) (v : V) :
    mass (layer grid j i) (fun a => hit v (ends grid a).2) ≤ b := by
  let g := grid j
  let w := g.radix i
  apply fiber_bound (layer_unique grid j i) (fun z =>
    port j i (g.paint i v z) (g.digit i v + w*(z/w)))
  · intro a _
    unfold hit; split <;> decide
  intro a ha hne
  obtain ⟨x,hx,c,hc,rfl⟩ := mem_layer grid j ha
  have he : g.paint i x c = v := by
    by_cases h : g.paint i x c = v
    · exact h
    · exact False.elim (hne (ite_eq_right h))
  subst v
  have hd : g.digit i x < w := g.range i hi x hx
  have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) hd
  let z := g.digit i x + w*(c/w)
  have hz : z < b := by
    obtain ⟨l,hl⟩ := g.divides i hi
    have hcl : c/w < l := Nat.div_lt_of_lt_mul (hl ▸ hc)
    rw [hl]
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left w hcl)
    rw [Nat.mul_succ]
    unfold z
    omega
  refine ⟨z,hz,?_⟩
  have hy := g.closed i hi x hx c hc
  have hback : g.paint i (g.paint i x c) z = x := by
    apply g.separate _ (g.closed i hi _ hy _ hz) x hx
    intro k hk
    by_cases h : k = i
    · subst k
      rw [g.set i hi _ hy _ hz]
      exact (Nat.add_mul_mod_self_left _ w _).trans (Nat.mod_eq_of_lt hd)
    · rw [g.keep i hi _ hy _ hz k hk h, g.keep i hi x hx _ hc k hk h]
  have hdiv : z / w = c / w := by
    unfold z
    rw [Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt hd,Nat.zero_add]
  rw [hback,g.set i hi x hx c hc,hdiv]
  exact congrArg (port j i x) (Nat.mod_add_div c w)

theorem outgoing (i : Nat) (v : V) :
    mass (layer grid j i) (fun a => hit v (ends grid a).1) ≤ b := by
  apply fiber_bound (layer_unique grid j i) (port j i v)
  · intro a _
    unfold hit; split <;> decide
  intro a ha hne
  obtain ⟨x,hx,c,hc,rfl⟩ := mem_layer grid j ha
  by_cases h : x = v
  · subst v; exact ⟨c,hc,rfl⟩
  · exact False.elim (hne (ite_eq_right h))

def here (v : V) : Bool := decide (v ∈ (grid j).nodes)

theorem degree (v : V) :
    load (ends grid) (wires grid j) v ≤ present (here grid j) v * (t * (b+b)) := by
  by_cases h : v ∈ (grid j).nodes
  · rw [show present (here grid j) v = 1 by simp [present,here,h], Nat.one_mul]
    unfold load wires
    rw [mjoin]
    calc
      _ ≤ mass (List.range t) (fun _ => b+b) := by
        apply mono
        intro i hi
        apply Nat.le_trans _ (Nat.add_le_add (outgoing grid j i v)
          (incoming grid j (List.mem_range.mp hi) v))
        rw [← mplus]
        apply mono
        intro a _
        by_cases hx : (ends grid a).1 = v <;> by_cases hy : (ends grid a).2 = v <;>
          simp [incident,hit,hx,hy]
      _ = _ := by simp [mconst]
  · calc
      _ ≤ mass (wires grid j) (fun _ => 0) := by
        apply mono
        intro a ha
        obtain ⟨i,hi,x,hx,c,hc,rfl⟩ := mem_wires grid j ha
        have hn : x ≠ v := fun he => h (he ▸ hx)
        have hp : (grid j).paint i x c ≠ v := fun he =>
          h (he ▸ (grid j).closed i hi x hx c hc)
        simp [incident,port,ends,hn,hp]
      _ ≤ _ := by simp [mconst]


/-- Pairs that agree in all coordinates already processed. -/
def aligned (s : Nat) (x y : V) : Prop :=
  x ∈ (grid j).nodes ∧ y ∈ (grid j).nodes ∧
  ∀ i, s ≤ i → i < t → (grid j).digit i x = (grid j).digit i y

def step {i : Nat} (hi : i < t) :
    Stage (ends grid) (wires grid j) (aligned grid j (i+1)) (aligned grid j i) b where
  colors := List.range b
  port := port j i
  edges := layer grid j i
  size := List.length_range
  subset := fun _ ha => List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,ha⟩
  palette := rfl
  inject := by intro v c d h; simpa [port] using h
  distinct := fun v => uniqMap List.nodup_range (by intro c d h; simpa [port] using h)
  source := fun _ _ => rfl
  endpoints := by
    intro x y h c hc
    obtain ⟨hx,hy,he⟩ := h
    have hc' := List.mem_range.mp hc
    refine ⟨List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨c,hc,rfl⟩⟩,
            List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr ⟨c,hc,rfl⟩⟩,
            (grid j).closed i hi x hx c hc', (grid j).closed i hi y hy c hc', ?_⟩
    intro k hk hk'
    simp only [ends,port]
    by_cases eq : k = i
    · subst k
      rw [(grid j).set i hi x hx c hc',(grid j).set i hi y hy c hc']
    · rw [(grid j).keep i hi x hx c hc' k hk' eq,
          (grid j).keep i hi y hy c hc' k hk' eq]
      exact he k (by omega) hk'
  incoming := incoming grid j hi

theorem grid_network (s : Nat) (hs : s ≤ t) :
    Network (ends grid) (wires grid j) b (aligned grid j s) s := by
  induction s with
  | zero =>
    exact .done (fun x y h => (grid j).separate x h.1 y h.2.1
      (fun i hi => h.2.2 i (Nat.zero_le _) hi))
  | succ s ih => exact .more (step grid j hs) (ih (by omega))

theorem grid_router [DecidableEq E] (phys : E → V × V) :
    Router phys (ends grid) (here grid j) (wires grid j) b (2*t) (2*t) := by
  apply to_router (grid_network grid j t (Nat.le_refl _))
  intro x y hx hy
  exact ⟨of_decide_eq_true hx, of_decide_eq_true hy, by intro i hi ht; omega⟩

variable [DecidableEq E] {phys : E → V × V} {G : List E} {js : List J}
    {q h W L C f m u : Nat}

theorem grid_cover
    (hn : js.Nodup)
    (covers : ∀ e ∈ G, ∃ j ∈ js, inside (here grid j) (phys e) = true)
    (overlap : ∀ v, mass js (fun j => present (here grid j) v) ≤ q)
    (diam : ∀ j ∈ js, ∀ x ∈ (grid j).nodes, ∀ y ∈ (grid j).nodes, AtMost phys G h (x,y)) :
    Cover phys (ends grid) G js (fun z => here grid z) (wires grid) Prod.fst q (t*(b+b)) h b
      (2*t) (2*t) := by
  have tags : ∀ j, ∀ a ∈ wires grid j, a.1 = j := by
    intro z a ha
    obtain ⟨_,_,_,_,_,_,rfl⟩ := mem_wires grid z ha
    rfl
  refine ⟨hn,fun z _ => tags z,uniqJoin hn Prod.fst (wires_unique grid) tags,
    covers,?_,overlap,fun z _ => degree grid z,fun z _ => grid_router grid z phys⟩
  intro z hz a ha
  obtain ⟨i,hi,x,hx,c,hc,rfl⟩ := mem_wires grid z ha
  exact diam z hz x hx _ ((grid z).closed i hi x hx c hc)


theorem grid_transfer {vs : List V} (K : List E)
    (hv : ∀ v, v ∈ vs) (inj : ∀ e e', phys e = phys e' → e = e')
    (hn : js.Nodup)
    (covers : ∀ e ∈ G, ∃ j ∈ js, inside (here grid j) (phys e) = true)
    (overlap : ∀ v, mass js (fun j => present (here grid j) v) ≤ q)
    (diam : ∀ j ∈ js, ∀ x ∈ (grid j).nodes, ∀ y ∈ (grid j).nodes, AtMost phys G h (x,y))
    (host : HostRouter phys (ends grid) G h W L C)
    (hw : q*(t*(b+b)) ≤ W) (hm : 1 < m) (hsize : vs.length ≤ m^(20*u))
    (hk : f*(m*(C*(2*t))) ≤ b)
    (hf : 1 ≤ f) (hc : 0 < C*(2*t)) (hl : 1 ≤ 2*t*L) :
    ∃ H : List E, H.length ≤ K.length + vs.length * (q*(t*(b+b))) * L ∧
      FaultSpanner phys (K ++ G) H f ((2*t*L)^(40*u+2)) :=
  finite_transfer K hv inj (grid_cover grid hn covers overlap diam) host hw hm hsize hk hf hc hl

/-- Explicit grid with b^t terminals. -/
def words (b : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | t+1 => (List.range b).flatMap fun i => (words b t).map (List.cons i)

theorem words_nodup (b t : Nat) : (words b t).Nodup := by
  induction t with
  | zero => simp [words]
  | succ t ih =>
    rw [words]
    apply uniqJoin List.nodup_range (fun w => w.headD 0)
    · intro x
      exact uniqMap ih (by intro u v h; simpa using h)
    · intro x a ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      rfl

theorem word_spec (x : List Nat) :
    x ∈ words b t ↔ x.length = t ∧ ∀ z ∈ x, z < b := by
  induction t generalizing x with
  | zero => cases x <;> simp [words]
  | succ t ih =>
    cases x with
    | nil => simp [words]
    | cons y ys =>
      simp [words, List.mem_range, ih]
      constructor
      · rintro ⟨h,hl,hm⟩
        exact ⟨hl,h,hm⟩
      · rintro ⟨hl,h,hm⟩
        exact ⟨h,hl,hm⟩

theorem word_count (b t : Nat) : (words b t).length = b^t := by
  induction t with
  | zero => simp [words]
  | succ t ih =>
    rw [words,List.length_flatMap,Nat.pow_succ,Nat.mul_comm]
    simp only [List.length_map,ih]
    simpa [mass] using mconst (List.range b) (b^t)

def standard (b t : Nat) : Box (List Nat) b t where
  nodes := words b t
  digit := fun i x => x[i]?.getD 0
  paint := fun i x c => x.set i c
  distinct := words_nodup b t
  radix := fun _ => b
  divides := fun _ _ => Nat.dvd_refl b
  range := by
    intro i hi x hx
    obtain ⟨hl,hm⟩ := (word_spec x).mp hx
    have hix : i < x.length := hl.symm ▸ hi
    rw [List.getElem?_eq_getElem hix]
    exact hm _ (List.getElem_mem hix)
  closed := by
    intro i _ x hx c hc
    obtain ⟨hl,hm⟩ := (word_spec x).mp hx
    apply (word_spec _).mpr
    refine ⟨by rw [List.length_set,hl], ?_⟩
    intro z hz
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
    rw [List.getElem_set hj]
    split
    · exact hc
    · exact hm _ (List.getElem_mem _)
  set := by
    intro i hi x hx c hc
    have h := (word_spec x).mp hx
    rw [List.getElem?_set_self (show i < x.length by omega)]
    exact (Nat.mod_eq_of_lt hc).symm
  keep := by
    intro i _ x _ c _ j _ hne
    rw [List.getElem?_set_ne (Ne.symm hne)]
  separate := by
    intro x hx y hy he
    have hl := ((word_spec x).mp hx).1
    have hr := ((word_spec y).mp hy).1
    apply List.ext_getElem (hl.trans hr.symm)
    intro i ix iy
    have h := he i (by omega)
    rw [List.getElem?_eq_getElem ix,List.getElem?_eq_getElem iy] at h
    exact h

theorem standard_router {E : Type} [DecidableEq E] (b t : Nat)
    (P : E → List Nat × List Nat) :
    let boxes := fun _ : Unit => standard b t
    Router P (ends boxes) (here boxes ()) (wires boxes ()) b (2*t) (2*t) :=
  grid_router _ _ P
end Grid


namespace Grid
variable {w b n p t : Nat}

def rectangleWords (b w t : Nat) : List (List Nat) :=
  (List.range w).flatMap fun i => (words b t).map (List.cons i)

theorem rectangle_count :
    (rectangleWords b w t).length = w*b^t := by
  rw [rectangleWords,List.length_flatMap]
  simp only [List.length_map,word_count]
  simpa [JointCover.mass] using JointCover.mconst (List.range w) (b^t)

theorem rectangle_distinct : (rectangleWords b w t).Nodup := by
  apply uniqJoin List.nodup_range (fun x => x.headD 0)
  · intro y
    exact uniqMap (words_nodup b t) (by intro u v h; simpa using h)
  · intro x a ha
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    rfl

def side (b w i : Nat) : Nat := if i = 0 then w else b

theorem rectangle_mem (x : List Nat) :
    x ∈ rectangleWords b w t ↔ x.length = t+1 ∧
      ∀ i, i < t+1 → x[i]?.getD 0 < side b w i := by
  cases x with
  | nil => simp [rectangleWords]
  | cons a l =>
    simp only [rectangleWords,List.mem_flatMap,List.mem_map,List.mem_range,
      List.cons.injEq,List.length_cons,Nat.succ.injEq]
    constructor
    · rintro ⟨i,hi,y,hy,rfl,rfl⟩
      obtain ⟨hl,hm⟩ := (word_spec _).mp hy
      refine ⟨hl,?_⟩
      intro j hj
      cases j with
      | zero => exact hi
      | succ j =>
        have h : j < y.length := by omega
        rw [List.getElem?_cons_succ,List.getElem?_eq_getElem h]
        exact hm _ (List.getElem_mem h)
    · rintro ⟨hl,hm⟩
      refine ⟨a,hm 0 (by omega),l,(word_spec _).mpr ⟨hl,?_⟩,rfl,rfl⟩
      intro z hz
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
      have h := hm (j+1) (by omega)
      rw [List.getElem?_cons_succ,List.getElem?_eq_getElem hj] at h
      exact h

def rectangle (hb : 0 < b) (hw : 0 < w) (hd : w ∣ b) (t : Nat) :
    Box (List Nat) b (t+1) where
  nodes := rectangleWords b w t
  digit := fun i x => x[i]?.getD 0
  paint := fun i x c => x.set i (c % side b w i)
  distinct := rectangle_distinct
  radix := side b w
  divides := by
    intro i _
    unfold side
    split
    · exact hd
    · exact Nat.dvd_refl _
  range := fun i hi x hx => ((rectangle_mem x).mp hx).2 i hi
  closed := by
    intro i hi x hx c _
    obtain ⟨hl,hm⟩ := (rectangle_mem _).mp hx
    apply (rectangle_mem _).mpr
    refine ⟨by rw [List.length_set,hl],?_⟩
    intro j hj
    by_cases h : i = j
    · subst j
      rw [List.getElem?_set_self (show i < x.length by omega)]
      exact Nat.mod_lt c (by unfold side; split <;> assumption)
    · rw [List.getElem?_set_ne h]
      exact hm j hj
  set := by
    intro i hi x hx c _
    have h := ((rectangle_mem _).mp hx).1
    rw [List.getElem?_set_self (show i < x.length by omega)]
    rfl
  keep := by
    intro i _ x _ c _ j _ hne
    rw [List.getElem?_set_ne (Ne.symm hne)]
  separate := by
    intro x hx y hy he
    have hl := ((rectangle_mem _).mp hx).1
    have hr := ((rectangle_mem _).mp hy).1
    apply List.ext_getElem (hl.trans hr.symm)
    intro i ix iy
    have h := he i (by omega)
    rw [List.getElem?_eq_getElem ix,List.getElem?_eq_getElem iy] at h
    exact h

theorem short_side {a : Nat} (ha : a ≤ n) (hn : n ≤ 2^p*a) :
    ∃ w, 0 < w ∧ w ∣ 2^p ∧ n ≤ w*a ∧ w*a ≤ n*2 := by
  induction p with
  | zero =>
    refine ⟨1,by decide,Nat.dvd_refl _,hn,?_⟩
    omega
  | succ p ih =>
    by_cases h : n ≤ 2^p*a
    · obtain ⟨w,hw,hd,hl,hr⟩ := ih h
      exact ⟨w,hw,Nat.dvd_trans hd (Nat.pow_dvd_pow _ (Nat.le_succ p)),hl,hr⟩
    · refine ⟨2^(p+1),Nat.two_pow_pos _,Nat.dvd_refl _,hn,?_⟩
      rw [Nat.pow_succ,Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_of_not_ge h)

structure Chart (b T n : Nat) where
  depth : Nat
  limit : depth ≤ T
  box : Box (List Nat) b depth
  enough : n ≤ box.nodes.length
  twice : box.nodes.length ≤ n*2

theorem chart_exists {T : Nat} (hb : b = 2^p) (hn : 0 < n) (hs : n ≤ b^T) :
    Nonempty (Chart b T n) := by
  induction T with
  | zero =>
    refine ⟨⟨0,Nat.le_refl _,standard b 0,hs,?_⟩⟩
    change (words b 0).length ≤ n*2
    rw [word_count,Nat.pow_zero]
    omega
  | succ T ih =>
    by_cases h : n ≤ b^T
    · obtain ⟨a⟩ := ih h
      exact ⟨⟨a.depth,Nat.le_succ_of_le a.limit,a.box,a.enough,a.twice⟩⟩
    · have hs' : n ≤ 2^p * b^T := by rw [← hb,Nat.mul_comm,← Nat.pow_succ]; exact hs
      obtain ⟨w,hw,hd,hl,hr⟩ := short_side (Nat.le_of_not_ge h) hs'
      have hb' : 0 < b := hb.symm ▸ Nat.two_pow_pos p
      have hd' : w ∣ b := hb.symm ▸ hd
      refine ⟨⟨T+1,Nat.le_refl _,rectangle hb' hw hd' T,?_,?_⟩⟩
      · change n ≤ (rectangleWords b w T).length
        rw [rectangle_count]; exact hl
      · change (rectangleWords b w T).length ≤ n*2
        rw [rectangle_count]; exact hr
end Grid

