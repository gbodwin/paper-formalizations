import Scoring
namespace ShortcutRAM
open Cmd E
variable {c : Config} {m s : Mem} {i j u v k a b x y d : Nat}

def initial (c : Config) := c.n*c.n*c.n+1

structure Best (c : Config) (m : Mem) (k d x y : Nat) : Prop where
  witness : d = initial c ∨
    (x < c.n ∧ y < c.n ∧ x*c.n+y < k ∧ Eligible c m x y ∧ d = score c m x y)
  order : ∀ u < c.n, ∀ v < c.n, u*c.n+v < k → Eligible c m u v →
    d < score c m u v ∨ (d = score c m u v ∧ x*c.n+y ≤ u*c.n+v)

theorem score_lt (hc : PriceBound c m) (hu : u < c.n) (hv : v < c.n) (he : Eligible c m u v) :
    score c m u v < initial c := Nat.succ_le_succ (sub_le hc hu hv he _ (Nat.le_refl _))

theorem Best.bound (H : Best c m k d x y) (hc : PriceBound c m) : d ≤ initial c := by
  rcases H.witness with rfl | ⟨hx,hy,_,he,rfl⟩
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (score_lt hc hx hy he)

theorem Best.keep (H : Best c m (u*c.n+v) d x y) (hc : PriceBound c m)
    (hu : u < c.n) (hv : v < c.n) (hh : Eligible c m u v → d ≤ score c m u v) :
    Best c m (u*c.n+v+1) d x y := by
  constructor
  · rcases H.witness with init|⟨hx,hy,hk,he,hd⟩
    · exact .inl init
    · exact .inr ⟨hx,hy,by omega,he,hd⟩
  intro i hi j hj hk he
  by_cases e : i*c.n+j = u*c.n+v
  · obtain ⟨rfl,rfl⟩ := (distinct hj hv).mp e
    have := hh he
    have := score_lt hc hu hv he
    rcases H.witness with init|⟨_,_,hl,_⟩ <;> omega
  exact H.order i hi j hj (by omega) he

theorem Best.replace (H : Best c m (u*c.n+v) d x y)
    (hu : u < c.n) (hv : v < c.n) (he : Eligible c m u v) (hd : score c m u v < d) :
    Best c m (u*c.n+v+1) (score c m u v) u v := by
  refine ⟨.inr ⟨hu,hv,by omega,he,rfl⟩,?_⟩
  intro i hi j hj hk he'
  by_cases e : i*c.n+j = u*c.n+v
  · obtain ⟨rfl,rfl⟩ := (distinct hj hv).mp e
    exact .inr ⟨rfl,Nat.le_refl _⟩
  have := H.order i hi j hj (by omega) he'
  omega

structure Leading (c : Config) (m : Mem) (k : Nat) (s : Mem) : Prop where
  tables : Tables m s
  best : Best c m k (register s 9) (register s 12) (register s 13)
  clock : register s 15 = register m 15

def pick (u v : E) := guard (reach u v * ((u =ₛ v) =ₛ 0)) (evaluate u v)
def scan := put 9 (N*N*N+1) >>ₛ each 3 fun u => each 4 (pick u)

theorem test_eligible (h : Room c) (ht : Tables m s) (hu : u < c.n)
    (hv : v < c.n) (h3 : register s 3 = u) (h4 : register s 4 = v) :
    (reach (r 3) (r 4) * (((r 3) =ₛ (r 4)) =ₛ 0)).eval c s ≠ 0 ↔ Eligible c m u v := by
  have e3 := reg_of h (by decide) h3 (h.fits (by omega))
  have e4 := reg_of h (by decide) h4 (h.fits (by omega))
  have reachEq : (reach (r 3) (r 4)).eval c s = word c (rd m 2 (u*c.n+v)) := by
    unfold reach
    rw [E.eval,eval_index h hu hv e3 e4,ht _ (by decide)]
  have zero := h.fits (x:=0) (by omega)
  have one := h.fits (x:=1) (by omega)
  change word c ((reach (r 3) (r 4)).eval c s * word c
    (if word c (if (r 3).eval c s = (r 4).eval c s then 1 else 0) = word c 0 then 1 else 0)) ≠ 0 ↔ _
  rw [reachEq,e3,e4]
  by_cases eq : u = v <;> simp [Eligible,eq,zero,one,ww]

def saveBest := put 9 (r 10) >>ₛ put 12 (r 3) >>ₛ put 13 (r 4)

theorem save (h : Room c) (hu : u < c.n) (hv : v < c.n)
    (h3 : register s 3 = u) (h4 : register s 4 = v) (h10 : register s 10 = d)
    (hd : d ≤ initial c) :
    act c saveBest s = setReg c (setReg c (setReg c s 9 d) 12 u) 13 v := by
  have hlim : initial c ≤ _ := cubic c
  have a : register (setReg c s 9 d) 3 = u := (get_other h (by decide) (by decide)).trans h3
  have b : register (setReg c (setReg c s 9 d) 12 u) 4 = v :=
    (get_other h (by decide) (by decide)).trans ((get_other h (by decide) (by decide)).trans h4)
  unfold saveBest
  rw [seq_act,seq_act,put_act h (by decide),put_act h (by decide),put_act h (by decide),
      reg_of h (by decide) h10 (h.fits (by omega)),reg_of h (by decide) a (h.fits (by omega)),
      reg_of h (by decide) b (h.fits (by omega))]

theorem pick_step (h : Room c) (hc : PriceBound c m) (hu : u < c.n) (hv : v < c.n)
    (H : Leading c m (u*c.n+v) s) (h3 : register s 3 = u) (h4 : register s 4 = v) :
    Leading c m (u*c.n+v+1) (act c (pick (r 3) (r 4)) s) ∧
    register (act c (pick (r 3) (r 4)) s) 3 = u := by
  have hlim : initial c ≤ _ := cubic c
  have ht := test_eligible h H.tables hu hv h3 h4
  unfold pick
  rw [guard_act]
  split
  · rename_i hz
    exact ⟨⟨H.tables,H.best.keep hc hu hv (fun he => False.elim (ht.mpr he hz)),H.clock⟩,h3⟩
  rename_i hn
  have he := ht.mp hn
  let t := act c measure s
  have ⟨hs,h10⟩ := measured h hc H.tables hu hv he h3 h4
  have tabs : Tables m t := fun i hi j => (hs.same i hi j).trans (H.tables i hi j)
  have h3' : register t 3 = u := (hs.regs 3 (by decide) (by decide) (by decide) (by decide)).trans h3
  have h4' : register t 4 = v := (hs.regs 4 (by decide) (by decide) (by decide) (by decide)).trans h4
  have h9 : register t 9 = register s 9 := hs.regs 9 (by decide) (by decide) (by decide) (by decide)
  have h12 : register t 12 = register s 12 := hs.regs 12 (by decide) (by decide) (by decide) (by decide)
  have h13 : register t 13 = register s 13 := hs.regs 13 (by decide) (by decide) (by decide) (by decide)
  have h15 : register t 15 = register m 15 :=
    (hs.regs 15 (by decide) (by decide) (by decide) (by decide)).trans H.clock
  have bound := H.best.bound hc
  have maxscore := score_lt hc hu hv he
  have cmp : ((r 10) <ₛ (r 9)).eval c t = if score c m u v < register s 9 then 1 else 0 := by
    change word c (if (r 10).eval c t < (r 9).eval c t then 1 else 0) = _
    rw [reg_of h (by decide) h10 (h.fits (by omega)),reg_of h (by decide) h9 (h.fits (by omega))]
    split <;> exact h.fits (by omega)
  unfold evaluate
  simp only [seq_act]
  change Leading c m _ (act c (guard ((r 10) <ₛ (r 9)) saveBest) t) ∧
    register (act c (guard ((r 10) <ₛ (r 9)) saveBest) t) 3 = u
  rw [guard_act,cmp]
  split
  · rename_i yes
    rw [ite_eq_right (by decide : ¬ (1:Nat) = 0), save h hu hv h3' h4' h10 (by omega)]
    refine ⟨⟨((tabs.put _ _ _).put _ _ _).put _ _ _,?_,?_⟩,?_⟩
    · rw [get_other h (by decide) (by decide),get_other h (by decide) (by decide),
        set_get h (by decide) (by omega),get_other h (by decide) (by decide),
        set_get h (by decide) (by omega),set_get h (by decide) (by omega)]
      exact H.best.replace hu hv he yes
    · rw [get_other h (by decide) (by decide),get_other h (by decide) (by decide),
        get_other h (by decide) (by decide),h15]
    · rw [get_other h (by decide) (by decide),get_other h (by decide) (by decide),
        get_other h (by decide) (by decide),h3']
  · rename_i no
    rw [ite_eq_left rfl]
    exact ⟨⟨tabs,by rw [h9,h12,h13]; exact H.best.keep hc hu hv (by omega),h15⟩,h3'⟩

theorem scan_correct (h : Room c) (hc : PriceBound c m) :
    Leading c m (c.n*c.n) (act c scan m) := by
  unfold scan
  rw [seq_act]
  apply grid h 3 4 (by decide) (by decide) (by decide) pick (Leading c m)
  · have hlim := cubic c
    have sq : c.n*c.n ≤ 64+4*c.n+4*c.n*c.n+4*c.n*c.n*c.n := by
      rw [Nat.mul_assoc 4 c.n c.n]; omega
    have e : (N*N*N+1).eval c m = initial c := by
      change word c (word c (word c (word c c.n * word c c.n) * word c c.n) + word c 1) = _
      rw [h.fits (by omega : c.n ≤ _+4*c.n*c.n*c.n),h.fits sq,
        h.fits (by omega : c.n*c.n*c.n ≤ _+4*c.n*c.n*c.n),
        h.fits (by omega : 1 ≤ _+4*c.n*c.n*c.n),h.fits hlim]
      rfl
    rw [put_act h (by decide),e]
    refine ⟨(fixed m).put _ _ _,⟨.inl (set_get h (by decide) hlim),?_⟩,
      get_other h (by decide) (by decide)⟩
    intro u hu v hv hk; omega
  · intro k s j x ht hj
    refine ⟨ht.tables.put _ _ _,?_,(get_other h (by omega) (by omega : j ≠ 15)).trans ht.clock⟩
    rw [get_other h (by omega) (by omega),get_other h (by omega) (by omega),
      get_other h (by omega) (by omega)]
    exact ht.best
  exact fun u hu v hv s H => pick_step h hc hu hv H

def EligibleSome (c : Config) (m : Mem) := ∃ u < c.n, ∃ v < c.n, Eligible c m u v

structure FirstMin (c : Config) (m : Mem) (u v : Nat) : Prop where
  row : u < c.n
  col : v < c.n
  valid : Eligible c m u v
  optimal : ∀ i < c.n, ∀ j < c.n, Eligible c m i j →
    score c m u v < score c m i j ∨
    (score c m u v = score c m i j ∧ u*c.n+v ≤ i*c.n+j)

def commitPick :=
  store 13 (ix (r 12) (r 13)) 1 >>ₛ
  store 21 (r 15) (r 12) >>ₛ store 22 (r 15) (r 13) >>ₛ
  store 23 (r 15) (r 9) >>ₛ up 15

theorem select_parts (c : Config) (m : Mem) :
    act c select m = act c commitPick (act c scan m) := by
  simp only [select,scan,seq_act,commitPick]
  rfl

theorem choose_correct (h : Room c) (hc : PriceBound c m) (he : EligibleSome c m) :
    ∃ u v, FirstMin c m u v ∧
      (∀ j, rd (act c select m) 13 j = if u*c.n+v = j then 1 else rd m 13 j) ∧
      rd (act c select m) 21 (word c (register m 15)) = u ∧
      rd (act c select m) 22 (word c (register m 15)) = v ∧
      rd (act c select m) 23 (word c (register m 15)) = score c m u v := by
  let s := act c scan m
  have H : Leading c m (c.n*c.n) s := scan_correct h hc
  rcases H.best.witness with init | ⟨hu,hv,_,he',hd⟩
  · obtain ⟨i,hi,j,hj,hv⟩ := he
    have := H.best.order i hi j hj (packed hi hj) hv
    have := score_lt hc hi hj hv
    omega
  let u := register s 12
  let v := register s 13
  have lim := cubic c
  have hb : score c m u v < initial c := score_lt hc hu hv he'
  have hlim : initial c ≤ _ := lim
  refine ⟨u,v,⟨hu,hv,he',?_⟩,?_⟩
  · intro i hi j hj h
    rw [← show register s 9 = score c m u v from hd]
    exact H.best.order i hi j hj (packed hi hj) h
  have h12 := reg_of (s:=s) (i:=12) h (by decide) (rfl : register s 12 = u)
    (h.fits (by omega))
  have h13 := reg_of (s:=s) (i:=13) h (by decide) (rfl : register s 13 = v)
    (h.fits (by omega))
  change score c m (register s 12) (register s 13) < initial c at hb
  have h9 := reg_of h (by decide) hd (h.fits (by omega))
  have h15 : (r 15).eval c s = word c (register m 15) := by
    rw [← H.clock]
    change word c (rd s 0 (word c 15)) = _
    rw [h.fits (by omega : 15 ≤ _+4*c.n*c.n*c.n)]; rfl
  have one : (1:E).eval c s = 1 := h.fits (x:=1) (by omega)
  have addr := eval_index h hu hv h12 h13
  have reg_stable (t : Mem) (b j x i : Nat) (hn : b%256 ≠ 0) :
      (r i).eval c (wr c t b j x) = (r i).eval c t := by
    change word c (rd _ 0 _) = word c (rd _ 0 _)
    rw [read_other hn]
    rfl
  have nxt : act c select m =
      let a := word c (register m 15)
      let t := wr c (wr c (wr c (wr c s 13 (u*c.n+v) 1) 21 a u) 22 a v) 23 a (score c m u v)
      act c (up 15) t := by
    rw [select_parts]
    change act c commitPick s = _
    unfold commitPick
    simp only [seq_act,store_act,reg_stable _ 13 _ _ _ (by decide),
      reg_stable _ 21 _ _ _ (by decide),reg_stable _ 22 _ _ _ (by decide),addr,h12,h13,h9,h15,one]
    rfl
  rw [nxt]
  dsimp only
  have unst (t : Mem) (b j x a i : Nat) (hn : b%256 ≠ a%256) :
      rd (wr c t b j x) a i = rd t a i := read_other hn
  have frm (t : Mem) (a i : Nat) (hn : 0 ≠ a%256) :
      rd (act c (up 15) t) a i = rd t a i := by
    unfold up; rw [put_act h (by decide)]; exact read_other hn
  have wu := h.fits (by dsimp [u]; omega : u ≤ _+4*c.n*c.n*c.n)
  have wv := h.fits (by dsimp [v]; omega : v ≤ _+4*c.n*c.n*c.n)
  have ws := h.fits (by dsimp [u,v]; omega : score c m u v ≤ _+4*c.n*c.n*c.n)
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    rw [frm _ _ _ (by decide),unst _ _ _ _ _ _ (by decide),unst _ _ _ _ _ _ (by decide),
      unst _ _ _ _ _ _ (by decide),read_write,h.fits (addr_le hu hv),
      h.fits (by omega : 1 ≤ _+4*c.n*c.n*c.n),H.tables _ (by decide)]
    simp [u,v]
  · rw [frm _ _ _ (by decide),unst _ _ _ _ _ _ (by decide),unst _ _ _ _ _ _ (by decide),
      read_write,ww,ite_eq_left ⟨rfl,rfl⟩,wu]
  · rw [frm _ _ _ (by decide),unst _ _ _ _ _ _ (by decide),read_write,ww,ite_eq_left ⟨rfl,rfl⟩,wv]
  · rw [frm _ _ _ (by decide),read_write,ww,ite_eq_left ⟨rfl,rfl⟩,ws]

end ShortcutRAM
