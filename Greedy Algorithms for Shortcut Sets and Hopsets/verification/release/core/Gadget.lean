import Paint
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow Pre E Cmd Cache
variable {c : Config} {k : ℕ} {m : Mem} {v : Fin c.n}

def baseAt (i : E) := 4*i+2
def placeAt (i : E) : Place → E
  | .entry => baseAt i
  | .bypass => baseAt i+1
  | .mark => baseAt i+2
  | .exit => baseAt i+3

theorem place_eval {i : E} (he : i.eval c m = v.val) (p : Place) :
    (placeAt i p).eval c m = loc (.part v p) := by
  have h := space c
  have := v.isLt
  have b : (baseAt i).eval c m = 4*v.val+2 := by
    rw [baseAt,evaladd,evalmul,he]
    change word c (word c (word c 4*v.val) + word c 2) = _
    rw [h.fits (x:=4) (by omega),h.fits (x:=2) (by omega),h.fits (x:=4*v.val) (by omega),
      h.fits (x:=4*v.val+2) (by omega)]
  cases p with
  | entry => exact b
  | bypass | mark | exit =>
    simp only [placeAt,evaladd,b,loc,zone]
    all_goals
      change word c (4*v.val+2+word c _) = _
      first | rw [h.fits (x:=1) (by omega)] | rw [h.fits (x:=2) (by omega)] | rw [h.fits (x:=3) (by omega)]
      apply h.fits; omega

def gadget (i : E) : Cmd :=
  let a := baseAt i
  ShortcutRAM.full 0 a >>ₛ ShortcutRAM.full a (a+1) >>ₛ ShortcutRAM.full (a+1) (a+3) >>ₛ
  store 5 (arc a (a+2)) 1 >>ₛ store 6 (arc a (a+2)) 1 >>ₛ
  store 5 (arc (a+2) (a+3)) 1 >>ₛ ShortcutRAM.full (a+3) 1

def cells (v : Fin c.n) : Region c :=
  plus (hit 5 .source (Vertex.entry v)) (
  plus (hit 5 (Vertex.entry v) (Vertex.bypass v)) (
  plus (hit 5 (Vertex.bypass v) (Vertex.exit v)) (
  plus (hit 5 (Vertex.entry v) (Vertex.mark v)) (
  plus (hit 6 (Vertex.entry v) (Vertex.mark v)) (
  plus (hit 5 (Vertex.mark v) (Vertex.exit v)) (hit 5 (Vertex.exit v) .sink))))))

def Local (c : Config) (k : ℕ) (v : Fin c.n) (cmd : Cmd) (P : Region c) :=
  ∀ m, register m 1 = k → register m 3 = v.val → Paint c k m (act c cmd m) P

theorem combine {p q : Cmd} {A B : Region c} (ha : Local c k v p A)
    (h1 : clear 1 p = true) (h3 : clear 3 p = true) (hb : Local c k v q B) :
    Local c k v (p >>ₛ q) (plus A B) := by
  intro m hk he
  rw [seq_act]
  exact (ha m hk he).seq (hb _ ((reg_fixed (space c) _ _ h1).trans hk)
    ((reg_fixed (space c) _ _ h3).trans he))

theorem gadget_correct (hn : 8 ≤ c.n) (hk : k ≤ c.n) (v : Fin c.n) :
    Local c k v (gadget (r 3)) (cells v) := by
  unfold gadget cells
  dsimp only
  repeat' first | apply combine | decide
  all_goals
    intro m h1 h3
    have h := space c
    have a := place_eval (v:=v) (small h v.isLt (by decide) h3)
    have z : (0:E).eval c m = loc (.source : Node c) := h.fits (x:=0) (by omega)
    have o : (1:E).eval c m = loc (.sink : Node c) := h.fits (x:=1) (by omega)
    have w : width.eval c m = k := (reg_eval h (by decide) (by rw [h1];omega)).trans h1
  · apply single hn (by decide) z (a .entry)
    rw [w]
    simp [target,capacity,ChainCoverFlow.edge,Vertex.entry,Vertex.mark,Vertex.exit,markInput,markOutput]
  · apply single hn (by decide) (a .entry) (a .bypass)
    rw [w]
    simp [target,capacity,ChainCoverFlow.edge,Vertex.entry,Vertex.mark,Vertex.exit,markInput,markOutput]
  · apply single hn (by decide) (a .bypass) (a .exit)
    rw [w]
    simp [target,capacity,ChainCoverFlow.edge,Vertex.entry,Vertex.mark,Vertex.exit,markInput,markOutput]
  · apply single hn (by decide) (a .entry) (a .mark)
    rw [o]
    simp [target,capacity,ChainCoverFlow.edge,Vertex.entry,Vertex.mark,Vertex.exit,markInput,markOutput,loc]
  · apply single hn (by decide) (a .entry) (a .mark)
    rw [o]
    simp [target,Vertex.entry,Vertex.mark,markInput,loc]
  · apply single hn (by decide) (a .mark) (a .exit)
    rw [o]
    simp [target,capacity,ChainCoverFlow.edge,Vertex.entry,Vertex.mark,Vertex.exit,markInput,markOutput,loc]
  · apply single hn (by decide) (a .exit) o
    rw [w]
    simp [target,capacity,ChainCoverFlow.edge,Vertex.entry,Vertex.mark,Vertex.exit,markInput,markOutput]
end ShortcutRAM.Dense
