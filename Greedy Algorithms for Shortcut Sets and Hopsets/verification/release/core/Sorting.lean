import Ranked
namespace ShortcutRAM.Pre
open E Cmd Cache
open scoped Classical
variable {c : Config} {m : Mem} {i j k : Nat}

def CountsAt (c : Config) (m : Mem) (k : Nat) :=
  ∀ a < k, rd m 4 a = count c a

theorem aScan (h : Room c) (hi : i < c.n) (e : register m 3 = i) (p : Exact c m c.n) :
    register (act c (scan aTest (r 3)) m) 6 = count c i := by
  apply scan_eq h e aTest (fun x => W c c.n x i) _ (by decide)
    (fun d hd => by simp [aTest,up,put,avoids,Ne.symm hd])
  intro j hj t tab ei ej en
  have iff := test h hj hi (small h hj (by decide) ej) (small h hi (by decide) ei)
  unfold mark at iff
  rw [tab 2 (by decide)] at iff
  have ok := iff.trans (p j hj i hi)
  rw [aTest,guard_act,num]
  split
  · rename_i zero; rw [ite_eq_right (fun z => ok.mpr z zero),en]
  · rename_i nz; rw [ite_eq_left (ok.mp nz)]
    exact tick h (Nat.le_trans (num_le _ _) (Nat.le_of_lt hj)) en

theorem counts_eq (h : Room c) (p : Exact c m c.n) :
    CountsAt c (act c counts m) c.n := by
  unfold counts
  apply And.left (b := Exact c _ c.n)
  apply each_inv h 3 _ (fun i s => CountsAt c s i ∧ Exact c s c.n)
    ⟨fun _ ha => by omega,p⟩
  intro i hi s hs
  let t := setReg c s 3 i
  let w := act c (scan aTest (r 3)) t
  have ei : register t 3 = i := set_small h hi s (by decide)
  have ew : register w 3 = i := (reg_fixed h _ _ (by decide)).trans ei
  have et : Exact c t c.n := fun _ ha _ hb => (mark_reg _ _ _ _ _ _).trans (hs.2 _ ha _ hb)
  have hw := aScan h hi ei et
  have hc : count c i ≤ c.n := num_le _ _
  have ev : (r 6).eval c w = count c i := (reg_eval h (by decide)
    (by change register (act c (scan aTest (r 3)) t) 6 ≤ _; omega)).trans hw
  constructor
  · intro a ha
    rw [seq_act,store_act,ev,small h hi (by decide) ew,read_write,
      h.fits (by omega : i ≤ _+4*c.n*c.n*c.n),h.fits (by omega : count c i ≤ _+4*c.n*c.n*c.n)]
    by_cases eq : i = a
    · rw [ite_eq_left ⟨rfl,eq⟩,eq]
    rw [ite_eq_right (fun hh => eq hh.2),frame _ _ _ (by decide)]
    exact (read_other (by decide : 0%256 ≠ 4%256)).trans (hs.1 _ (by omega))
  · intro a ha b hb
    unfold mark
    rw [frame _ _ _ (by decide)]
    exact et _ ha _ hb

theorem bScan (h : Room c) (hi : i < c.n) (e : register m 3 = i) (p : CountsAt c m c.n) :
    register (act c (scan bTest (r 3)) m) 6 = pos c i := by
  apply scan_eq h e bTest (fun x => earlier c x i) _ (by decide)
    (fun d hd => by simp [bTest,up,put,avoids,Ne.symm hd])
  intro j hj t tab ei ej en
  have a := small h hi (by decide) ei
  have b := small h hj (by decide) ej
  have lt (x y : Nat) : word c (if x<y then 1 else 0) = if x<y then 1 else 0 :=
    h.fits (by split <;> omega)
  have eq (x y : Nat) : word c (if x=y then 1 else 0) = if x=y then 1 else 0 :=
    h.fits (by split <;> omega)
  have read {z d : Nat} {s : Mem} (hz : z < c.n) (es : (r d).eval c s = z)
      (ts : Tables m s) : (atWord 4 (r d)).eval c s = count c z := by
    have : count c z ≤ c.n := num_le _ _
    rw [E.eval,es,ts _ (by decide),p z hz,h.fits (by omega : count c z ≤ _+4*c.n*c.n*c.n)]
  let g := guard (atWord 4 (r 4) <ₛ atWord 4 (r 3)) (up 6)
  let s := act c g t
  have e3 : register s 3 = i := (reg_fixed h g _ (by decide)).trans ei
  have e4 : register s 4 = j := (reg_fixed h g _ (by decide)).trans ej
  have ts : Tables m s := fun d hd z =>
    (frame c g t (by simp [g,up,put,avoids,Ne.symm hd]) z).trans (tab d hd z)
  have aa := small h hi (by decide) e3
  have bb := small h hj (by decide) e4
  have n := tick h (Nat.le_trans (num_le _ _) (Nat.le_of_lt hj)) en
  have hfirst : s = (if count c j < count c i then act c (up 6) t else t) := by
    unfold s g
    rw [guard_act,E.eval,read hj b tab,read hi a tab,Op.apply,lt]
    split <;> simp_all only [ite_true,ite_false,Nat.one_ne_zero] <;> grind
  rw [bTest,seq_act,guard_act,evalmul,E.eval,read hj bb ts,read hi aa ts,E.eval,bb,aa,
    Op.apply,Op.apply,lt,eq,num]
  change register (if _ then s else act c (up 6) s) 6 = _
  unfold earlier at n en ⊢
  rw [hfirst]
  have z := h.fits (by omega : 0 ≤ _+4*c.n*c.n*c.n)
  have o := h.fits (by omega : 1 ≤ _+4*c.n*c.n*c.n)
  rcases Nat.lt_trichotomy (count c j) (count c i) with l|l|l
  · simp [l,Nat.ne_of_lt l,z,n]
  · by_cases w : j < i <;> simp [l,w,z,o,en,n]
  · simp [Nat.not_lt.mpr (Nat.le_of_lt l),Ne.symm (Nat.ne_of_lt l),z,en]

theorem table_eq (h : Room c) (p : CountsAt c m c.n) :
    ∀ a < c.n, order c (act c orderTable m) (pos c a) = a := by
  unfold orderTable
  suffices (∀ a < c.n, order c (act c (each 3 fun i => scan bTest i >>ₛ store 3 (r 6) i) m)
      (pos c a) = a) ∧ CountsAt c (act c orderTable m) c.n from this.1
  apply each_inv h 3 _ (fun i s => (∀ a < i, order c s (pos c a) = a) ∧ CountsAt c s c.n)
    ⟨fun _ ha => by omega,p⟩
  intro i hi s hs
  let t := setReg c s 3 i
  let w := act c (scan bTest (r 3)) t
  have ei : register t 3 = i := set_small h hi s (by decide)
  have ew : register w 3 = i := (reg_fixed h _ _ (by decide)).trans ei
  have ct : CountsAt c t c.n := fun _ ha =>
    (read_other (by decide : 0%256 ≠ 4%256)).trans (hs.2 _ ha)
  have ev := small h (pos_lt hi) (by decide) (bScan h hi ei ct)
  constructor
  · intro a ha
    have := pos_lt hi
    unfold order
    rw [seq_act,store_act,ev,small h hi (by decide) ew,read_write,
      h.fits (by omega : pos c i ≤ _+4*c.n*c.n*c.n),h.fits (by omega : i ≤ _+4*c.n*c.n*c.n)]
    by_cases eq : i = a
    · rw [ite_eq_left ⟨rfl,congrArg (pos c) eq⟩,h.fits (by omega : i ≤ _+4*c.n*c.n*c.n),eq]
    rw [ite_eq_right (fun hh => eq (inj hi (by omega) hh.2)),frame _ _ _ (by decide)]
    unfold setReg; rw [read_other (by decide : 0%256 ≠ 3%256)]
    exact hs.1 _ (by omega)
  · intro a ha
    rw [frame _ _ _ (by decide)]
    exact ct _ ha
end ShortcutRAM.Pre
