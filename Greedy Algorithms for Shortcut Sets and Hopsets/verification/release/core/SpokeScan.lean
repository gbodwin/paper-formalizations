import Chunks
namespace ShortcutRAM.Dense
open GreedyShortcuts Pre Cache E Cmd Queue
variable {c : Config} {m t u : Mem} {d i j k a l : ℕ} {xs ys : List Pair} {x : Pair}
open PathBlocks PathFour
variable {b : ℕ}
open PathOutput (endpoint count_le_size endpoint_even endpoint_odd)

theorem save_point (R : RangeOK c) (hd : d < slots c) {p : ℕ → ℕ}
    (s : Points c m d l p) {x y : E} (ex : x.eval c m=l) (ey : y.eval c m=p l)
    (hl : p l < Pre.size c d) : Points c (act c (store 18 x y) m) d (l+1) p := by
  have h := space c
  have fit := hl.trans_le (R.lens _ hd)
  have addr : word c l = l := by
    rw [←ex,word_eq,Nat.mod_eq_of_lt (eval_fits c m x)]
  refine ⟨s.1.fixed _ rfl rfl rfl rfl rfl,fun j hj => ?_⟩
  rw [store_act,ex,ey,read_write,addr,h.fits (x:=p l) (by omega)]
  split
  · rename_i e;rw [e.2];exact ⟨rfl,e.2 ▸ hl⟩
  rename_i e;exact s.2 j (by omega)

def endpointsAt (a k b : ℕ) := fun i => a+endpoint k b i
theorem save_both (R : RangeOK c) (hd : d < slots c) (p : Info c m a k b j)
    (s : Points c m d (2*j) (endpointsAt a k b)) (low : a+k ≤ Pre.size c d) :
    Points c (act c (saveB (r 11)) (act c (saveA (r 11)) m)) d (2*(j+1)) (endpointsAt a k b) := by
  have h := space c
  have lim := p.lt.trans_le (count_le_size k p.pos)
  have l := p.low
  obtain ⟨bs,be,_⟩ := block_bounds k j p.pos p.lt
  have ev {t : Mem} (q : Info c t a k b j) : (2*r 11).eval c t=2*j := by
    rw [evalmul,readR (by decide) q.idx (by unfold Fits;omega),show (2:E).eval c t=2 from rfl]
    exact h.fits (by omega)
  have t : Points c (act c (saveA (r 11)) m) d (2*j+1) (endpointsAt a k b) := by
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

def arm (a k b j : ℕ) (e : Pair) := ∃ t < PathBlocks.size k b j,
  putEdge (a+PathBlocks.start b j) (a+PathBlocks.start b j+t) e ∨
  putEdge (a+PathBlocks.start b j+t) (a+last k b j) e

theorem speak_exact (R : RangeOK c) (hd : d < slots c) (p : Info c m a k b j)
    (s : staticRow c m d) (low : a+k ≤ Pre.size c d) :
    Ink c d m (act c (speak (r 11)) m) (arm a k b j) := by
  have h := space c
  obtain ⟨bs,be,sz⟩ := block_bounds k j p.pos p.lt
  have lim := p.lim
  let send := fun t => emit (r 3) (bc (r 11)) (bc (r 11)+t)
  let recv := fun t => emit (r 3) (bc (r 11)+t) (bz (r 11)-1)
  let body := fun t => send t >>ₛ recv t
  apply And.right (a:=Info c (act c (speak (r 11)) m) a k b j ∧ staticRow c (act c (speak (r 11)) m) d)
  apply ink_loop 13 1 p.read.2.2 (by omega) body (fun _ u => Info c u a k b j ∧ staticRow c u d)
    ⟨p,s⟩ (fun t e => putEdge (a+PathBlocks.start b j) (a+PathBlocks.start b j+t) e ∨
      putEdge (a+PathBlocks.start b j+t) (a+last k b j) e)
  rintro t ht u ⟨q,g⟩
  let z := setReg c u 13 t
  have v : Info c z a k b j :=
    ⟨q.head.reg (by decide) (by decide) _,(get_other h (by decide) (by decide)).trans q.len,
      (get_other h (by decide) (by decide)).trans q.idx,q.low,q.pos,q.lim,q.lt⟩
  have st : staticRow c z d := g.reg (by decide) (by decide) (by decide) _
  have w := v.fixed (send (r 13)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have st' := st.fixed (send (r 13)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have idx : register z 13 = t := set_get h (by decide) (by omega)
  have loc {m : Mem} (g : Info c m a k b j) (r' : register m 13=t) :
      (bc (r 11)+r 13).eval c m = a+PathBlocks.start b j+t := by
    rw [evaladd,g.read.1,readR (by decide) r' (by unfold Fits;omega)]
    have := g.low;exact h.fits (by omega)
  have va : a+PathBlocks.start b j < Pre.size c d := by omega
  have vb : a+PathBlocks.start b j+t < Pre.size c d := by unfold PathBlocks.size at ht;omega
  have vc : a+last k b j < Pre.size c d := by unfold last;omega
  refine ⟨⟨v.fixed _ (by decide) (by decide) (by decide) (by decide) (by decide),
    st.fixed _ (by decide) (by decide) (by decide) (by decide) (by decide)⟩,?_⟩
  dsimp only [body];rw [seq_act]
  exact (ink_emit R hd st va vb v.read.1 (loc v idx)).seq
    (ink_emit R hd st' vb vc (loc w ((reg_fixed h (send (r 13)) _ (by decide)).trans idx)) w.read.2.1)
    (fun _ => Iff.rfl)
end ShortcutRAM.Dense
