import Stop
namespace ShortcutRAM.Cache
open E Cmd
variable {c : Config} {m t : Mem} {src row i v j k : Nat}

def index (c : Config) (src row v : Nat) := (src*c.n+row)*c.n+v
def read (c : Config) (t : Mem) (src row v : Nat) := word c (rd t 20 (index c src row v))
def order (c : Config) (m : Mem) (i : Nat) := word c (rd m 3 i)
def WellIndexed (c : Config) (m : Mem) := ∀ i < c.n, order c m i < c.n
def admitted (s u v : E) := (edge u v + chosen u v)*allowed s u v

/-- The one-dimensional recurrence on an isolated price vector. -/
def initialRow (c : Config) (m : Mem) (row v : Nat) :=
  if row = v then ((0:E) <ₛ color (lit row)).eval c m else c.n+1

def relaxRow (c : Config) (m : Mem) (src i v : Nat) (p : Nat → Nat) (j : Nat) :=
  let u := order c m i
  if (admitted (lit src) (lit u) (lit v)).eval c m = 0 then p j else
    if v = j then word c (min (p v) (word c (p u + (charge (lit u) (lit v)).eval c m))) else p j

def sweep (c : Config) (m : Mem) (src row : Nat) : Nat → Nat → Nat
 | 0 => initialRow c m row
 | k+1 => relaxRow c m src (k/c.n) (k%c.n) (sweep c m src row k)

theorem sweep_step (_hi : i < c.n) (hv : v < c.n) :
    sweep c m src row (i*c.n+v+1) =
      relaxRow c m src i v (sweep c m src row (i*c.n+v)) := by
  have hp : 0 < c.n := by omega
  rw [sweep,Nat.mul_comm i c.n,Nat.mul_add_div hp,Nat.div_eq_of_lt hv,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hv]

theorem ixBound (hs : src < c.n) (hr : row < c.n) (hv : v < c.n) :
    index c src row v ≤ 64+4*c.n+4*c.n*c.n+4*c.n*c.n*c.n := by
  have hh := Nat.mul_le_mul_right c.n (packed hs hr)
  rw [Nat.succ_mul] at hh
  unfold index
  have := cubic c
  omega

theorem evalLoc (h : Room c) (hs : src < c.n) (hr : row < c.n) (hv : v < c.n)
    {a b d : E} (ha : a.eval c t = src) (hb : b.eval c t = row) (hd : d.eval c t = v) :
    (loc a b d).eval c t = index c src row v := by
  change word c (word c ((ix a b).eval c t * word c c.n) + d.eval c t) = _
  have := ixBound hs hr hv
  unfold index at this ⊢
  rw [eval_index h hs hr ha hb,hd,h.fits (by omega : c.n ≤ _+4*c.n*c.n*c.n),
    h.fits (by omega : (src*c.n+row)*c.n ≤ _+4*c.n*c.n*c.n),h.fits this]

structure Prefix (c : Config) (m : Mem) (k : Nat) (t : Mem) : Prop where
  fixed : ∀ b, b%256 ≠ 0 → b%256 ≠ 20 → ∀ j, rd t b j = rd m b j
  earlier : ∀ s < c.n, ∀ r < c.n, s*c.n+r < k → ∀ j < c.n,
    read c t s r j = sweep c m s r (c.n*c.n) j

structure Inside (c : Config) (m : Mem) (src row : Nat) (t : Mem) : Prop
    extends Prefix c m (src*c.n+row) t where
  a : register t 3 = src
  b : register t 4 = row

theorem Prefix.reg (H : Prefix c m k t) (i x : Nat) : Prefix c m k (setReg c t i x) := by
  refine ⟨fun b h0 h20 j => (read_other (Ne.symm h0)).trans (H.fixed b h0 h20 j),?_⟩
  intro a ha b hb hl j hj
  unfold read setReg
  rw [read_other (by decide : 0%256 ≠ 20%256)]
  exact H.earlier a ha b hb hl j hj

theorem Inside.reg (H : Inside c m src row t) (h : Room c)
    (hi : i = 5 ∨ i = 6) (x : Nat) : Inside c m src row (setReg c t i x) :=
  ⟨H.toPrefix.reg _ _,(get_other h (by omega) (by omega : i ≠ 3)).trans H.a,
    (get_other h (by omega) (by omega : i ≠ 4)).trans H.b⟩

theorem read_reg (c : Config) (t : Mem) (i x a b j : Nat) :
    read c (setReg c t i x) a b j = read c t a b j := by
  unfold read setReg; rw [read_other (by decide : 0%256 ≠ 20%256)]

theorem Inside.write (H : Inside c m src row t) (h : Room c)
    (hs : src < c.n) (hr : row < c.n) (hv : v < c.n) (x : Nat) :
    Inside c m src row (wr c t 20 (index c src row v) x) := by
  refine ⟨⟨fun b h0 h20 j => (read_other (Ne.symm h20)).trans (H.fixed b h0 h20 j),?_⟩,
    (read_other (by decide : 20%256 ≠ 0%256)).trans H.a,
    (read_other (by decide : 20%256 ≠ 0%256)).trans H.b⟩
  intro a ha b hb hl j hj
  have ne : index c src row v ≠ index c a b j := fun e =>
    Nat.ne_of_gt hl ((distinct hv hj).mp e).1
  unfold read
  rw [read_write,h.fits (ixBound hs hr hv),ite_eq_right (fun e => ne e.2)]
  exact H.earlier a ha b hb hl j hj

theorem read_write_row (h : Room c) (hs : src < c.n) (hr : row < c.n)
    (hv : v < c.n) (hj : j < c.n) (x : Nat) :
    read c (wr c t 20 (index c src row v) x) src row j =
      if v = j then word c x else read c t src row j := by
  unfold read
  rw [read_write,h.fits (ixBound hs hr hv)]
  simp only [index,distinct hv hj,true_and]
  split <;> simp [*,ww]

def init (s y : E) := (each 5 fun v => store 20 (loc s y v) high) >>ₛ
    store 20 (loc s y y) (0 <ₛ color y)
def inner (s y i v : E) :=
  let u := top i
  guard (admitted s u v) (store 20 (loc s y v) (least (price s y v) (price s y u + charge u v)))
def rowLoop (s y : E) := (each 5 fun v => store 20 (loc s y v) high) >>ₛ
    store 20 (loc s y y) (0 <ₛ color y) >>ₛ each 5 fun i => each 6 (inner s y i)
theorem grouped (c : Config) (s y : E) (m : Mem) :
    act c (rowLoop s y) m =
      act c (each 5 fun i => each 6 (inner s y i)) (act c (init s y) m) := by
  simp only [seq_act,rowLoop,init]

theorem initialized (h : Room c) (hs : src < c.n) (hr : row < c.n) (H : Inside c m src row t) :
    let q := act c (init (r 3) (r 4)) t
    Inside c m src row q ∧ ∀ j < c.n, read c q src row j = initialRow c m row j := by
  let p := each 5 fun v => store 20 (loc (r 3) (r 4) v) high
  have initial : Inside c m src row (act c p t) ∧ ∀ j < c.n, read c (act c p t) src row j = c.n+1 := by
    apply each_inv h 5 (fun v => store 20 (loc (r 3) (r 4) v) high)
      (fun k w => Inside c m src row w ∧ ∀ j < k, read c w src row j = c.n+1)
    · exact ⟨H,fun j hj => by omega⟩
    intro i hi w hw
    have W := hw.1.reg h (i:=5) (by decide) i
    have e := evalLoc h hs hr hi (reg_of h (by decide) W.a (h.fits (by omega)))
      (reg_of h (by decide) W.b (h.fits (by omega)))
      (reg_of h (by decide) (set_get (m:=w) (i:=5) (x:=i) h (by decide) (by omega)) (h.fits (by omega)))
    have eh (z : Mem) : high.eval c z = c.n+1 := by
      change word c (word c c.n + word c 1) = _
      rw [h.fits (by omega : c.n ≤ _+4*c.n*c.n*c.n),h.fits (by omega : 1 ≤ _+4*c.n*c.n*c.n),
        h.fits (by omega : c.n+1 ≤ _+4*c.n*c.n*c.n)]
    rw [store_act,e,eh]
    refine ⟨W.write h hs hr hi _,?_⟩
    intro j hj
    rw [read_write_row h hs hr hi (by omega : j < c.n),read_reg]
    split
    · exact h.fits (by omega)
    · exact hw.2 _ (by omega)
  let z := act c p t
  have hz : Inside c m src row z := initial.1
  have er := reg_of h (by decide) hz.b (h.fits (by omega))
  have e := evalLoc h hs hr hr (reg_of h (by decide) hz.a (h.fits (by omega))) er er
  have col : (color (r 4)).eval c z = (color (lit row)).eval c m := by
    unfold color
    rw [E.eval,E.eval,reglit h (m:=m) (by decide) hz.b]
    simp only [E.eval,hz.fixed 10 (by decide) (by decide)]
  have bit : (0 <ₛ color (r 4)).eval c z = (0 <ₛ color (lit row)).eval c m := by
    rw [E.eval,E.eval,col]; rfl
  dsimp only [init]
  rw [seq_act,store_act,e,bit]
  refine ⟨hz.write h hs hr hr _,?_⟩
  intro j hj
  rw [read_write_row h hs hr hr hj,eval_word,initial.2 _ hj]
  rfl

theorem Inside.atEq (H : Inside c m src row t) {d : Nat} (hd : d%256 ≠ 0)
    (hd' : d%256 ≠ 20) {a b : E} (e : a.eval c t = b.eval c m) :
    (atWord d a).eval c t = (atWord d b).eval c m := by
  rw [E.eval,E.eval,e,H.fixed _ hd hd']

theorem transition (H : Inside c m src row t) {a b d l p q : E}
    (ha : a.eval c t = l.eval c m) (hb : b.eval c t = p.eval c m)
    (hd : d.eval c t = q.eval c m) :
    (admitted a b d).eval c t = (admitted l p q).eval c m ∧
    (charge b d).eval c t = (charge p q).eval c m := by
  have f : (edge b d).eval c t = (edge p q).eval c m :=
    H.atEq (by decide : 1%256 ≠ 0) (by decide) (eqIx hb hd)
  have g : (chosen b d).eval c t = (chosen p q).eval c m :=
    H.atEq (by decide : 13%256 ≠ 0) (by decide) (eqIx hb hd)
  have cb : (color b).eval c t = (color p).eval c m :=
    H.atEq (by decide : 10%256 ≠ 0) (by decide) hb
  have cd : (color d).eval c t = (color q).eval c m :=
    H.atEq (by decide : 10%256 ≠ 0) (by decide) hd
  have ne : (need a d).eval c t = (need l q).eval c m :=
    H.atEq (by decide : 19%256 ≠ 0) (by decide) (eqIx ha hd)
  constructor
  · simp only [admitted,allowed,evalmul,E.eval,cb,cd,f,g,ne]
  · simp only [charge,shared,evalsub,E.eval,cb,cd]

structure Row (c : Config) (m : Mem) (src row k : Nat) (t : Mem) : Prop
    extends Inside c m src row t where
  cells : ∀ j < c.n, read c t src row j = sweep c m src row k j

theorem row_step (h : Room c) (hs : src < c.n) (hr : row < c.n) (hi : i < c.n) (hv : v < c.n)
    (H : Row c m src row (i*c.n+v) t) (ho : WellIndexed c m)
    (h5 : register t 5 = i) (h6 : register t 6 = v) :
    let w := act c (inner (r 3) (r 4) (r 5) (r 6)) t
    Row c m src row (i*c.n+v+1) w ∧ register w 5 = i := by
  let u := order c m i
  have hu : u < c.n := ho i hi
  have ra := reg_of h (by decide) H.a (h.fits (by omega))
  have rb := reg_of h (by decide) H.b (h.fits (by omega))
  have rv := reg_of h (by decide) h6 (h.fits (by omega))
  have ru : (top (r 5)).eval c t = u := by
    unfold top
    rw [E.eval,reg_of h (by decide) h5 (h.fits (by omega)),H.fixed 3 (by decide) (by decide)]
    rfl
  have eu : (top (r 5)).eval c t = (lit u).eval c m :=
    ru.trans (h.fits (by omega : u ≤ _ + 4*c.n*c.n*c.n)).symm
  have tr := transition H.toInside (reglit (m:=m) h (by decide) H.a) eu
    (reglit h (by decide) h6)
  have tv := evalLoc h hs hr hv ra rb rv
  have tu := evalLoc h hs hr hu ra rb ru
  let F := sweep c m src row (i*c.n+v)
  have pv : (price (r 3) (r 4) (r 6)).eval c t = F v := by
    unfold price; rw [E.eval,tv]; exact H.cells _ hv
  have pu : (price (r 3) (r 4) (top (r 5))).eval c t = F u := by
    unfold price; rw [E.eval,tu]; exact H.cells _ hu
  dsimp only [inner]
  rw [guard_act,tr.1]
  split
  · rename_i no
    refine ⟨⟨H.toInside,?_⟩,h5⟩
    intro j hj
    rw [sweep_step hi hv]
    simp only [relaxRow,show order c m i = u from rfl,no,ite_true]
    exact H.cells _ hj
  rename_i yes
  rw [store_act,tv]
  refine ⟨⟨H.toInside.write h hs hr hv _,?_⟩,(read_other (by decide : 20%256 ≠ 0%256)).trans h5⟩
  intro j hj
  rw [read_write_row h hs hr hv hj,eval_word,sweep_step hi hv,H.cells _ hj]
  unfold relaxRow
  dsimp only
  rw [ite_eq_right yes]
  split
  · unfold least
    rw [E.eval,evaladd,pv,pu,tr.2]
    rfl
  · rfl

theorem rows (h : Room c) (hs : src < c.n) (hr : row < c.n) (H : Inside c m src row t)
    (ho : WellIndexed c m) :
    Row c m src row (c.n*c.n) (act c (rowLoop (r 3) (r 4)) t) := by
  rw [grouped]
  apply grid h 5 6 (by decide) (by decide) (by decide) (inner (r 3) (r 4)) (Row c m src row)
  · have hx := initialized h hs hr H
    exact ⟨hx.1,hx.2⟩
  · intro k w i x hw hi
    exact ⟨hw.toInside.reg h hi _,fun j hj => (read_reg _ _ _ _ _ _ _).trans (hw.cells _ hj)⟩
  exact fun i hi v hv w H => row_step h hs hr hi hv H ho

theorem tabulated (h : Room c) (ho : WellIndexed c m) :
    ∀ s < c.n, ∀ y < c.n, ∀ j < c.n,
    read c (act c tabulate m) s y j = sweep c m s y (c.n*c.n) j := by
  have H : Prefix c m (c.n*c.n) (act c (each 3 fun s => each 4 (rowLoop s)) m) := by
    apply grid h 3 4 (by decide) (by decide) (by decide) rowLoop (Prefix c m)
    · exact ⟨fun _ _ _ _ => rfl,fun _ _ _ _ h => by omega⟩
    · exact fun _ _ _ _ P _ => P.reg _ _
    intro s hs y hy w P h3 h4
    have R := rows h hs hy (t:=w) ⟨P,h3,h4⟩ ho
    refine ⟨⟨R.fixed,?_⟩,R.a⟩
    intro a ha b hb hlt j hj
    by_cases e : a*c.n+b = s*c.n+y
    · obtain ⟨rfl,rfl⟩ := (distinct hb hy).mp e
      exact R.cells _ hj
    exact R.earlier a ha b hb (by omega) j hj
  have eq : act c tabulate m = act c (each 3 fun s => each 4 (rowLoop s)) m := by
    rfl
  intro a ha b hb j hj
  rw [eq]
  exact H.earlier a ha b hb (packed ha hb) j hj

end ShortcutRAM.Cache
