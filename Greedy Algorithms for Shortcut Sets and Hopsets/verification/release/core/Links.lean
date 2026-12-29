import Gadget
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow Pre E Cmd Cache
variable {c : Config} {k : ℕ} {m : Mem}

structure Fixed (c : Config) (k : ℕ) (m : Mem) : Prop where
  width : register m 1 = k
  graph : ∀ v w : Fin c.n, word c (rd m 1 (v.val*c.n+w.val)) ≠ 0 ↔ Pre.graph c v w

theorem Fixed.reg (s : Fixed c k m) {i : ℕ} (hi : i ≤ 64) (e : i ≠ 1) (z : ℕ) :
    Fixed c k (setReg c m i z) := by
  refine ⟨(get_other (space c) hi e).trans s.width,fun v w => ?_⟩
  unfold setReg;rw [read_other (by decide : 0%256 ≠ 1%256)]
  exact s.graph v w

theorem Fixed.after (s : Fixed c k m) (p : Cmd) (a : clear 1 p = true) (b : avoids 1 p = true) :
    Fixed c k (act c p m) := by
  refine ⟨(reg_fixed (space c) _ _ a).trans s.width,fun v w => ?_⟩
  rw [frame _ _ _ b]
  exact s.graph v w

def link (a b : E) := guard (ShortcutRAM.edge a b)
  (ShortcutRAM.full (baseAt a + 3) (baseAt b))

def linked (v w : Fin c.n) : Region c := fun b x y =>
  graph c v w ∧ hit 5 (Vertex.exit v) (Vertex.entry w) b x y

theorem links (hn : 8 ≤ c.n) (hk : k ≤ c.n) (v : Fin c.n)
    (s : Fixed c k m) (ev : register m 3 = v.val) :
    Paint c k m (act c (each 4 (link (r 3))) m) (wholeRegion (linked (c:=c) v)) := by
  apply scan 4 _ (fun z => Fixed c k z ∧ register z 3 = v.val) _ ⟨s,ev⟩
  intro w t h
  let z := setReg c t 4 w.val
  have rr := space c
  have st : Fixed c k z := h.1.reg (by decide) (by decide) w.val
  have e3 : register z 3 = v.val := (get_other rr (by decide) (by decide)).trans h.2
  have e4 : register z 4 = w.val := set_small rr w.isLt _ (by decide)
  have a := small rr v.isLt (by decide) e3
  have d := small rr w.isLt (by decide) e4
  have bit : (ShortcutRAM.edge (r 3) (r 4)).eval c z ≠ 0 ↔ graph c v w := by
    rw [ShortcutRAM.edge,E.eval,eval_index rr v.isLt w.isLt a d]
    exact st.graph v w
  refine ⟨⟨st.after _ (by decide) (by decide),(reg_fixed rr _ _ (by decide)).trans e3⟩,?_⟩
  rw [link,guard_act]
  split
  · rename_i e
    exact fun _ _ _ _ => ⟨Or.inl rfl,fun bad => False.elim (bit.mpr bad.1 e)⟩
  · rename_i e
    have g := bit.mp e
    have ne : v ≠ w := fun eq => g.1 (congrArg Fin.val eq)
    have w1 : width.eval c z = k := (reg_eval rr (by decide) (by rw [st.width];omega)).trans st.width
    have val : width.eval c z = target c k 5 (Vertex.exit v) (Vertex.entry w) := by
      rw [w1]
      simp [target,capacity,ChainCoverFlow.edge,Vertex.entry,Vertex.exit,Vertex.mark,markInput,
        markOutput,ne,g]
    exact (single hn (by decide) (place_eval (v:=v) a .exit)
      (place_eval (v:=w) d .entry) val).weaken (fun _ _ _ h => h.2)

def build (i : E) :=
  let a := baseAt i
  ShortcutRAM.full 0 a >>ₛ ShortcutRAM.full a (a+1) >>ₛ ShortcutRAM.full (a+1) (a+3) >>ₛ
  store 5 (arc a (a+2)) 1 >>ₛ store 6 (arc a (a+2)) 1 >>ₛ
  store 5 (arc (a+2) (a+3)) 1 >>ₛ ShortcutRAM.full (a+3) 1 >>ₛ each 4 (link i)
theorem build_eq (c : Config) (i : E) (m : Mem) :
    act c (build i) m = act c (each 4 (link i)) (act c (gadget i) m) := by
  simp only [build,gadget,seq_act]

def fields (v : Fin c.n) : Region c := plus (cells v) (wholeRegion (linked (c:=c) v))
def allocated (c : Config) : Region c :=
  plus (hit 5 .source .sink) (wholeRegion (fields (c:=c)))

theorem build_matrix (hn : 8 ≤ c.n) (hk : k ≤ c.n) (s : Fixed c k m) :
    Paint c k m (act c splitNetwork m) (allocated c) := by
  have h := space c
  have z : (0:E).eval c m = loc (.source : Node c) := h.fits (x:=0) (by omega)
  have o : (1:E).eval c m = loc (.sink : Node c) := h.fits (x:=1) (by omega)
  have w : width.eval c m = k := (reg_eval h (by decide) (by rw [s.width];omega)).trans s.width
  have val : width.eval c m = target c k 5 .source .sink := by
    rw [w];simp [target,capacity,ChainCoverFlow.edge,Vertex.entry,Vertex.mark,markInput,markOutput]
  change Paint c k m (act c (ShortcutRAM.full 0 1 >>ₛ each 3 build) m) _
  rw [seq_act]
  apply (single hn (by decide) z o val).seq
  apply scan 3 build (Fixed c k) _ (s.after _ (by decide) (by decide))
  intro v t p
  have st := p.reg (i:=3) (by decide) (by decide) v.val
  have eq : register (setReg c t 3 v.val) 3 = v.val := set_small h v.isLt _ (by decide)
  refine ⟨st.after _ (by decide) (by decide),?_⟩
  rw [build_eq]
  exact (gadget_correct hn hk v _ st.width eq).seq
    (links hn hk v (st.after _ (by decide) (by decide)) ((reg_fixed h _ _ (by decide)).trans eq))
end ShortcutRAM.Dense
