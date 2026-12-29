import LinkSixteen
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Transport
variable {α β : Type} {o : Weak.Port α} {q : OracleQ n}
def ship (β : Type) : Box (List β) (List β) :=
  (move β).route (fun x => ((x,[]),())) (fun x _ => x)
theorem shipT (x : List β) : (ship β).Runs (Copy.time x.length) x x := by
  unfold ship
  apply Box.wiring _ _ _ () (moveT x [])
  · rfl
  · exact List.append_nil x
def receive : Box (Store × Grid) (Store × Grid) :=
  (ship Symbol).carry Grid ▷▷ (ship (Option Bool)).route (fun (a,b) => (b,a)) (fun b a => (a,b))
def session (o : Weak.Port α) := ship Symbol ▷▷ call o ▷▷ receive
def buffered (o : Weak.Port α) : Weak.Port (session o).S :=
  ⟨(session o).start,(session o).step,(session o).out⟩
def load (n w : ℕ) := n*n*(w+1)
def size (n w : ℕ) := load n w+(n+1+(n+1))
def price (n w U : ℕ) :=
  let t := Copy.time (load n w)
  Box.join t (Box.join U (Box.join t (Copy.time (n+1+(n+1)))))
theorem cost (n w U : ℕ) :
    price n w U=U+4*load n w+2*(n+1+(n+1))+9 := by
  unfold price Copy.time Box.join;ring
theorem bufferedT {b : ℕ} (ho : Weak.Contract o q w b U) :
    Weak.Contract (buffered o) q w b (price n w U) := by
  intro M h
  let x := mcode w M
  let y := reply (q M)
  change (session o).Runs _ x (x,y)
  rw [price,show load n w=x.length from (lengthM w M).symm,
    show n+1+(n+1)=y.length from (glen _).symm]
  unfold session receive
  refine (shipT x).seqT ((callT ho h).seqT (((shipT x).keep y).seqT ?_))
  apply Box.wiring _ _ _ x (shipT y) <;> rfl
theorem routed (ho : port o q (toleranceBits n k κ) κ U) :
    port (buffered o) q (toleranceBits n k κ) κ (price n (scale n k κ) U) := bufferedT ho
end Transport
end GraphRegularity.Gate.Trial.Handoff
