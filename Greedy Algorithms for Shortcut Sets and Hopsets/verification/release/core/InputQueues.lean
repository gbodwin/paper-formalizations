import Rows
namespace ShortcutRAM.Fast
open GreedyShortcuts Pre Cache E Cmd Queue ShortcutRAM.Dense
variable {seedMem : Mem} {c : Config} {m t u : Mem} {d i j k a l b : ℕ} {xs ys : List Pair} {x : Pair}

open PathBlocks PathFour
open PathOutput (count_le_size)
open PathOutput (endpoint endpoint_even endpoint_odd)

variable {q : ShortcutRAM.Dense.Layout} {S : Schedule} {V G : Edges}

theorem simulate (hq : q.OK) (law : Law S V G (0,0)) (r' f : ℕ)
    (hr : r' ≤ 64) (ne : r'≠q.tail) {bound : E} (he : bound.eval c m = k)
    (hk : k ≤ f*(c.n+1)) (lim : k ≤ 2*c.n) (body : E → Cmd)
    (P : Mem → Prop) (init : P m) (reset : ∀ t, P t → ∀ j, P (setReg c t r' j))
    (p : ShortcutRAM.Dense.Tape q m 0 xs) (h : Jobs S V xs) (enough : bill S xs ≤ k)
    (step : ∀ i t x ys, P t → register t r'=i → ShortcutRAM.Dense.Tape q t i (x::ys) →
      i+(x::ys).length ≤ 2*c.n → V x → S.active x = true →
      let z := act c (body (r r')) t
      P z ∧ ShortcutRAM.Dense.Tape q z (i+1) (ys ++ (S.children x).filter S.active) ∧ Ink seedMem c d t z (S.localEdge x)) :
    Ink seedMem c d m (act c (doFor r' f bound (fun j => guard (j <ₛ r q.tail) (body j))) m)
      (S.run k xs) := by
  let I := fun j t => P t ∧ ∃ ys, waiting q t j ys ∧ Jobs S V ys ∧ bill S ys+j ≤ k ∧
    ∀ u v, (selectedAt c t u v ∨ project seedMem c d (S.run (k-j) ys) u v) ↔
      (selectedAt c m u v ∨ project seedMem c d (S.run k xs) u v)
  suffices I k (act c (doFor r' f bound (fun j => guard (j <ₛ r q.tail) (body j))) m) by
    obtain ⟨_,ys,_,_,_,eq⟩ := this
    intro u v;simpa [project,Schedule.run] using eq u v
  apply loopInv c r' f he hk _ I
  · exact ⟨init,xs,.inl p,h,enough,fun _ _ => by simp⟩
  rintro j hj t ⟨inv,ys,wait,jobs,budget,eq⟩
  have h := space c
  let z := setReg c t r' j
  have l : Fits c j := by unfold Fits;omega
  have reg : register z r'=j := set_get h hr l
  have tail : register z q.tail = register t q.tail := get_other h hr ne
  have small : j+ys.length ≤ 2*c.n := by have := jobs.bound law;omega
  have high : register t q.tail ≤ j+ys.length := wait.elim (fun b => b.1.le)
    (fun b => b.2.trans (Nat.le_add_right _ _))
  have rt : q.tail ≤ 64 := by rcases hq with rfl|rfl <;> decide
  have old (a b : Fin c.n) : selectedAt c z a b ↔ selectedAt c t a b := by
    unfold selectedAt z setReg;rw [read_other (by decide : 0%256≠13%256)]
  rw [guard_act,test_lt,readR hr reg l,readR rt tail (by unfold Fits;omega)]
  cases ys with
  | nil =>
    simp only [List.length_nil,add_zero] at high
    rw [ite_eq_right (not_lt.mpr high),ite_eq_left rfl]
    refine ⟨reset _ inv _,[],.inr ⟨rfl,tail.le.trans (by omega)⟩,jobs,by simp [bill];omega,fun a b => ?_⟩
    rw [old,← eq a b]
    simp [project,run_nil]
  | cons x ys =>
    have tape := wait.resolve_right (by simp)
    have go : j < register t q.tail := by rw [tape.1,List.length_cons];omega
    rw [ite_eq_left go,ite_eq_right Nat.one_ne_zero]
    obtain ⟨v,active⟩ := jobs x (by simp)
    obtain ⟨next,b,e⟩ := step j z x ys (reset _ inv _) reg (tape.reg hq c hr ne j) small v active
    refine ⟨next,_,.inl b,?_,?_,fun a b => ?_⟩
    · intro u hu
      rcases List.mem_append.mp hu with hy|hy
      · exact jobs _ (List.mem_cons_of_mem _ hy)
      obtain ⟨mem,act⟩ := List.mem_filter.mp hy
      exact ⟨law.down x v active _ mem,act⟩
    · have := law.cost x v active
      have := filter_le S (S.children x)
      simp only [bill,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at *
      omega
    rw [e,old,←eq a b,show k-j=k-(j+1)+1 by omega,or_assoc,←project_or]
    simp only [Schedule.run]

def Points (seedMem : Mem) (c : Config) (m : Mem) (d l : ℕ) (p : ℕ → ℕ) :=
  staticRow seedMem c m d ∧ ∀ j < l, rd m 18 j = p j ∧ p j < rowLength seedMem c d

variable {p : ℕ → ℕ}
theorem Points.fixed (s : Points seedMem c m d l p) (z : Cmd)
    (h1 : clear 1 z = true) (h3 : clear 3 z = true) (h2 : avoids 2 z = true)
    (h11 : avoids 11 z = true) (h12 : avoids 12 z = true) (h18 : avoids 18 z = true) :
    Points seedMem c (act c z m) d l p := by
  refine ⟨s.1.fixed _ h1 h3 h2 h11 h12,fun j hj => ?_⟩
  rw [frame _ _ _ h18];exact s.2 j hj

theorem Points.reg (s : Points seedMem c m d l p) {r : ℕ} (hr : r ≤ 64) (ne : r≠1) (ne' : r≠3)
    (v : ℕ) : Points seedMem c (setReg c m r v) d l p :=
  ⟨s.1.reg hr ne ne' v,fun j hj =>
    ⟨(read_other (by decide : 0%256≠18%256)).trans (s.2 j hj).1,(s.2 j hj).2⟩⟩

theorem Points.read (s : Points seedMem c m d l p) (R : RangeOK seedMem c) (hd : d < slots seedMem c)
    {a : E} (ea : a.eval c m = j) (hj : j < l) :
    (point a).eval c m = p j := by
  have h := (s.2 j hj).2.trans_le (R.lens _ hd)
  rw [point,E.eval,ea,(s.2 j hj).1];exact (space c).fits (by omega)

def MedJob (seedMem : Mem) (c : Config) (d l : ℕ) (p : ℕ → ℕ) (i a k : ℕ) (xs : List Pair) (m : Mem) :=
  Points seedMem c m d l p ∧ register m 7 = i ∧ ShortcutRAM.Dense.Tape MQ m i ((a,k)::xs)

theorem left_ink (R : RangeOK seedMem c) (hd : d < slots seedMem c) (hl : l ≤ 2*c.n) (hi : i ≤ 2*c.n)
    (low : a+k ≤ l) (active : 1 < k) (job : MedJob seedMem c d l p i a k xs m) :
    MedJob seedMem c d l p i a k xs (act c (leftFan (r 7)) m) ∧
    Ink seedMem c d m (act c (leftFan (r 7)) m) (fun e => ∃ j < k/2, putEdge (p (a+j)) (p (a+k/2)) e) := by
  have h := space c
  have v := med_read (c:=c) job.2.2 job.2.1 hi (by omega)
  let body := fun j : E => emit (r 3) (point (ma (r 7)+j)) (point (mp (r 7)))
  apply ink_loop 8 2 v.half (by omega) body (fun _ => MedJob seedMem c d l p i a k xs) job
    (fun j => putEdge (p (a+j)) (p (a+k/2)))
  intro j hj t q
  let z := setReg c t 8 j
  have pts : Points seedMem c z d l p := q.1.reg (by decide) (by decide) (by decide) _
  have reg : register z 7=i := (get_other h (by decide) (by decide)).trans q.2.1
  have tape : ShortcutRAM.Dense.Tape MQ z i ((a,k)::xs) := q.2.2.reg (.inr rfl) c (by decide) (by decide) _
  have w := med_read (c:=c) tape reg hi (by omega)
  have idx : (r 8).eval c z = j :=
    readR (by decide) (set_get h (by decide) (by omega)) (by unfold Fits;omega)
  have u : (ma (r 7)+r 8).eval c z = a+j := by
    rw [evaladd,w.off,idx];exact h.fits (by omega)
  refine ⟨⟨pts.fixed _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    (reg_fixed h _ _ (by decide)).trans reg,tape.fixed c _ (by decide) (by decide) (by decide)⟩,?_⟩
  exact ink_emit R hd pts.1 (pts.2 (a+j) (by omega)).2 (pts.2 (a+k/2) (by omega)).2
    (pts.read R hd u (by omega)) (pts.read R hd w.pivot (by omega))

theorem right_ink (R : RangeOK seedMem c) (hd : d < slots seedMem c) (hl : l ≤ 2*c.n) (hi : i ≤ 2*c.n)
    (low : a+k ≤ l) (active : 1 < k) (job : MedJob seedMem c d l p i a k xs m) :
    MedJob seedMem c d l p i a k xs (act c (rightFan (r 7)) m) ∧
    Ink seedMem c d m (act c (rightFan (r 7)) m) (fun e => ∃ j < k-k/2-1, putEdge (p (a+k/2)) (p (a+k/2+1+j)) e) := by
  have h := space c
  have v := med_read (c:=c) job.2.2 job.2.1 hi (by omega)
  let body := fun j : E => emit (r 3) (point (mp (r 7))) (point (mp (r 7)+1+j))
  apply ink_loop 8 2 v.rest (by omega) body (fun _ => MedJob seedMem c d l p i a k xs) job
    (fun j => putEdge (p (a+k/2)) (p (a+k/2+1+j)))
  intro j hj t q
  let z := setReg c t 8 j
  have pts : Points seedMem c z d l p := q.1.reg (by decide) (by decide) (by decide) _
  have reg : register z 7=i := (get_other h (by decide) (by decide)).trans q.2.1
  have tape : ShortcutRAM.Dense.Tape MQ z i ((a,k)::xs) := q.2.2.reg (.inr rfl) c (by decide) (by decide) _
  have w := med_read (c:=c) tape reg hi (by omega)
  have idx : (r 8).eval c z = j :=
    readR (by decide) (set_get h (by decide) (by omega)) (by unfold Fits;omega)
  have u : (mp (r 7)+1+r 8).eval c z = a+k/2+1+j := by
    rw [evaladd,w.next,idx];exact h.fits (by omega)
  refine ⟨⟨pts.fixed _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    (reg_fixed h _ _ (by decide)).trans reg,tape.fixed c _ (by decide) (by decide) (by decide)⟩,?_⟩
  exact ink_emit R hd pts.1 (pts.2 (a+k/2) (by omega)).2 (pts.2 (a+k/2+1+j) (by omega)).2
    (pts.read R hd w.pivot (by omega)) (pts.read R hd u (by omega))

theorem med_children (job : MedJob seedMem c d l p i a k xs m) (lo : a+k ≤ 2*c.n)
    (hi : i+((a,k)::xs).length ≤ 2*c.n) :
    ShortcutRAM.Dense.Tape MQ (act c (enqueueLeft (r 7) >>ₛ enqueueRight (r 7)) m) (i+1)
      (xs ++ ((mid p).children (a,k)).filter (mid p).active) := by
  have h := space c
  have v := med_read (c:=c) job.2.2 job.2.1 (by omega) lo
  let z := act c (enqueueLeft (r 7)) m
  have left : ShortcutRAM.Dense.Tape MQ z i (((a,k)::xs)++keepQ MQ a (k/2)) :=
    enqueue_exact job.2.2 (.inr rfl) (by unfold Fits;omega) (by unfold Fits;omega)
      (by unfold Fits;omega) v.off v.half ((med_stable c m _ _).1.trans v.half)
  have w := med_read (c:=c) left ((reg_fixed h (enqueueLeft (r 7)) m (by decide)).trans job.2.1)
    (by omega) lo
  have le : (keepQ MQ a (k/2)).length ≤ 1 := by unfold keepQ;split <;> simp
  have right := enqueue_exact left (.inr rfl) (by unfold Fits;rw [List.length_append];omega)
    (by unfold Fits;omega) (by unfold Fits;omega) w.next w.rest ((med_stable c z _ _).2.trans w.rest)
  rw [seq_act]
  have eq : ((mid p).children (a,k)).filter (mid p).active =
      keepQ MQ a (k/2) ++ keepQ MQ (a+k/2+1) (k-k/2-1) := by
    have one (x : Pair) : [x].filter (mid p).active = keepQ MQ x.1 x.2 := by
      rcases x with ⟨a,b⟩;by_cases g : 1 < b <;> simp [mid,keepQ,MQ,g]
    exact (List.filter_append (l₁:=[(a,k/2)]) (l₂:=[(a+k/2+1,k-k/2-1)]) (p:=(mid p).active)).trans
      (congrArg₂ List.append (one _) (one _))
  rw [eq,←List.append_assoc]
  exact Tape.pop right

theorem save_point (R : RangeOK seedMem c) (hd : d < slots seedMem c) {p : ℕ → ℕ}
    (s : Points seedMem c m d l p) {x y : E} (ex : x.eval c m=l) (ey : y.eval c m=p l)
    (hl : p l < rowLength seedMem c d) : Points seedMem c (act c (store 18 x y) m) d (l+1) p := by
  have h := space c
  have fit := hl.trans_le (R.lens _ hd)
  have addr : word c l = l := by
    rw [←ex,word_eq,Nat.mod_eq_of_lt (eval_fits c m x)]
  refine ⟨s.1.fixed _ rfl rfl rfl rfl rfl,fun j hj => ?_⟩
  rw [store_act,ex,ey,read_write,addr,h.fits (x:=p l) (by omega)]
  split
  · rename_i e;rw [e.2];exact ⟨rfl,e.2 ▸ hl⟩
  rename_i e;exact s.2 j (by omega)

theorem save_both (R : RangeOK seedMem c) (hd : d < slots seedMem c) (p : Info c m a k b j)
    (s : Points seedMem c m d (2*j) (endpointsAt a k b)) (low : a+k ≤ rowLength seedMem c d) :
    Points seedMem c (act c (saveB (r 11)) (act c (saveA (r 11)) m)) d (2*(j+1)) (endpointsAt a k b) := by
  have h := space c
  have lim := p.lt.trans_le (count_le_size k p.pos)
  have l := p.low
  obtain ⟨bs,be,_⟩ := block_bounds k j p.pos p.lt
  have ev {t : Mem} (q : Info c t a k b j) : (2*r 11).eval c t=2*j := by
    rw [evalmul,readR (by decide) q.idx (by unfold Fits;omega),show (2:E).eval c t=2 from rfl]
    exact h.fits (by omega)
  have t : Points seedMem c (act c (saveA (r 11)) m) d (2*j+1) (endpointsAt a k b) := by
    apply save_point R hd s (ev p)
    · rw [endpointsAt,endpoint_even];exact p.read.1
    rw [endpointsAt,endpoint_even];omega
  have q := p.fixed (saveA (r 11)) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show 2*(j+1)=2*j+1+1 by omega]
  apply save_point R hd t
  · rw [evaladd,ev q,show (1:E).eval c (act c (saveA (r 11)) m)=1 from rfl]
    exact h.fits (by omega)
  · rw [endpointsAt,endpoint_odd];exact q.read.2.1
  rw [endpointsAt,endpoint_odd,last];omega

theorem speak_exact (R : RangeOK seedMem c) (hd : d < slots seedMem c) (p : Info c m a k b j)
    (s : staticRow seedMem c m d) (low : a+k ≤ rowLength seedMem c d) :
    Ink seedMem c d m (act c (speak (r 11)) m) (arm a k b j) := by
  have h := space c
  obtain ⟨bs,be,sz⟩ := block_bounds k j p.pos p.lt
  have lim := p.lim
  let send := fun t => emit (r 3) (bc (r 11)) (bc (r 11)+t)
  let recv := fun t => emit (r 3) (bc (r 11)+t) (bz (r 11)-1)
  let body := fun t => send t >>ₛ recv t
  apply And.right (a:=Info c (act c (speak (r 11)) m) a k b j ∧ staticRow seedMem c (act c (speak (r 11)) m) d)
  apply ink_loop 13 1 p.read.2.2 (by omega) body (fun _ u => Info c u a k b j ∧ staticRow seedMem c u d)
    ⟨p,s⟩ (fun t e => putEdge (a+PathBlocks.start b j) (a+PathBlocks.start b j+t) e ∨
      putEdge (a+PathBlocks.start b j+t) (a+last k b j) e)
  rintro t ht u ⟨q,g⟩
  let z := setReg c u 13 t
  have v : Info c z a k b j :=
    ⟨q.head.reg (by decide) (by decide) _,(get_other h (by decide) (by decide)).trans q.len,
      (get_other h (by decide) (by decide)).trans q.idx,q.low,q.pos,q.lim,q.lt⟩
  have st : staticRow seedMem c z d := g.reg (by decide) (by decide) (by decide) _
  have w := v.fixed (send (r 13)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have st' := st.fixed (send (r 13)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have idx : register z 13 = t := set_get h (by decide) (by omega)
  have loc {m : Mem} (g : Info c m a k b j) (r' : register m 13=t) :
      (bc (r 11)+r 13).eval c m = a+PathBlocks.start b j+t := by
    rw [evaladd,g.read.1,readR (by decide) r' (by unfold Fits;omega)]
    have := g.low;exact h.fits (by omega)
  have va : a+PathBlocks.start b j < rowLength seedMem c d := by omega
  have vb : a+PathBlocks.start b j+t < rowLength seedMem c d := by unfold PathBlocks.size at ht;omega
  have vc : a+last k b j < rowLength seedMem c d := by unfold last;omega
  refine ⟨⟨v.fixed _ (by decide) (by decide) (by decide) (by decide) (by decide),
    st.fixed _ (by decide) (by decide) (by decide) (by decide) (by decide)⟩,?_⟩
  dsimp only [body];rw [seq_act]
  exact (ink_emit R hd st va vb v.read.1 (loc v idx)).seq
    (ink_emit R hd st' vb vc (loc w ((reg_fixed h (send (r 13)) _ (by decide)).trans idx)) w.read.2.1)
    (fun _ => Iff.rfl)

structure ChunkInv (seedMem : Mem) (c : Config) (d i a k b : ℕ) (xs : List Pair) (j : ℕ) (m : Mem) : Prop where
  points : Points seedMem c m d (2*j) (endpointsAt a k b)
  reg4 : register m 4=i
  reg10 : register m 10=b
  tape : ShortcutRAM.Dense.Tape BQ m i ((a,k)::(xs++subchunks a k b j))

theorem chunk_step (R : RangeOK seedMem c) (hd : d < slots seedMem c) (low : a+k ≤ rowLength seedMem c d)
    (lim : i+((a,k)::xs).length ≤ 2*c.n) (hb : 0 < b) (le : b ≤ c.n)
    (hj : j < PathBlocks.count k b) (inv : ChunkInv seedMem c d i a k b xs j m) :
    let z := setReg c m 11 j
    let t := act c (eachChunk (r 11)) z
    ChunkInv seedMem c d i a k b xs (j+1) t ∧ Ink seedMem c d z t (arm a k b j) := by
  have h := space c
  have val := low.trans (R.lens d hd)
  have jl := hj.trans_le (count_le_size k hb)
  let z := setReg c m 11 j
  have tape : ShortcutRAM.Dense.Tape BQ z i ((a,k)::(xs++subchunks a k b j)) :=
    inv.tape.reg (.inl rfl) c (by decide) (by decide) _
  have r4 : register z 4 = i := (get_other h (by decide) (by decide)).trans inv.reg4
  have p : Info c z a k b j :=
    ⟨header_of tape r4 (by omega) val,(get_other h (by decide) (by decide)).trans inv.reg10,
      set_get h (by decide) (by omega),val,hb,le,hj⟩
  let l := saveA (r 11)
  let r' := saveB (r 11)
  let w := act c r' (act c l z)
  have pt := save_both R hd p (inv.points.reg (by decide) (by decide) (by decide) j) low
  have pw : Info c w a k b j := (p.fixed l (by decide) (by decide) (by decide) (by decide)
    (by decide)).fixed r' (by decide) (by decide) (by decide) (by decide) (by decide)
  have tw := (tape.fixed c l (by decide) (by decide) (by decide)).fixed c r'
    (by decide) (by decide) (by decide)
  have w4 : register w 4=i := (reg_fixed h r' _ (by decide)).trans ((reg_fixed h l _ (by decide)).trans r4)
  have bound : (subchunks a k b j).length ≤ j :=
    List.length_filter_le _ _ |>.trans (by simp)
  have tq := push_child pw tw w4 (by simp only [List.length_cons,List.length_append] at *;omega)
  let q := act c (bp (r 11)) w
  have q4 : register q 4=i := (reg_fixed h _ _ (by decide)).trans w4
  have iq : Info c q a k b j :=
    ⟨header_of tq q4 (by omega) val,(reg_fixed h _ _ (by decide)).trans pw.len,
      (reg_fixed h _ _ (by decide)).trans pw.idx,val,hb,le,hj⟩
  have ptq := pt.fixed (bp (r 11)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only [eachChunk];rw [seq_act,seq_act,seq_act]
  refine ⟨⟨ptq.fixed _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    (reg_fixed h (speak (r 11)) _ (by decide)).trans q4,
    (reg_fixed h (speak (r 11)) _ (by decide)).trans iq.len,?_⟩,?_⟩
  · rw [chunk_next,←List.append_assoc]
    exact tq.fixed c _ (by decide) (by decide) (by decide)
  exact Ink.before (z:=l) (by decide) (Ink.before (z:=r') (by decide)
    (Ink.before (z:=bp (r 11)) (by decide) (speak_exact R hd iq ptq.1 low)))

theorem process_exact (R : RangeOK seedMem c) (hd : d < slots seedMem c) (low : a+k ≤ rowLength seedMem c d)
    (lim : i+((a,k)::xs).length ≤ 2*c.n) (hb : 0 < b) (le : b ≤ c.n)
    (reg : register m 12 = PathBlocks.count k b) (init : ChunkInv seedMem c d i a k b xs 0 m) :
    ChunkInv seedMem c d i a k b xs (PathBlocks.count k b) (act c processBlocks m) ∧
    Ink seedMem c d m (act c processBlocks m) (spoke a k b) := by
  have lim' := (count_le_size k hb).trans (Nat.le_trans (Nat.le_add_left _ _) (low.trans (R.lens _ hd)))
  exact ink_loop 11 1 (readR (by decide) reg (by unfold Fits;omega)) (by omega) eachChunk
    (ChunkInv seedMem c d i a k b xs) init (arm a k b) (fun _ hj _ inv => chunk_step R hd low lim hb le hj inv)

theorem initial_tape (R : RangeOK seedMem c) (hd : d < slots seedMem c) (st : staticRow seedMem c m d) :
    ShortcutRAM.Dense.Tape BQ (act c blockStart m) 0 ((block c.n).keep (0,rowLength seedMem c d)) := by
  have h := space c
  let z := act c (put 5 0) m
  have base : ShortcutRAM.Dense.Tape BQ z 0 [] := by
    refine ⟨?_,by simp⟩
    change register (act c (put 5 0) m) 5 = 0
    rw [put_act h (by decide)];exact set_get h (by decide) (x:=0) (by omega)
  have dd := hd.trans_le R.width
  have low := R.lens _ hd
  have s := st.fixed (put 5 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e : (len (r 3)).eval c z = rowLength seedMem c d := by
    rw [len,E.eval,small h dd (by decide) s.2,s.1.2 11 (by decide)];rfl
  rw [blockStart,seq_act];exact enqueue_root base low e
end ShortcutRAM.Fast
