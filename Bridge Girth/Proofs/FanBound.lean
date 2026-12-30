import Removal
set_option autoImplicit false
namespace Bridge.Clean.Fan
variable {P V : Type} {s : Rows P V} {E : Edge P V} {ps : List P} {vs : List V}
  {k n p T I j M : Nat}

theorem Pack.board {t : List (Packet P V)} (b : Pack s t) :
    Board s t Packet.x Packet.a Packet.b Packet.c :=
  ⟨⟨fun _ m => (b.ok _ m).1,fun u a v c e q => b.sep u a v c q (.inl e)⟩,
   ⟨fun _ m => (b.ok _ m).2.1,fun u a v c e q => b.sep u a v c q (.inr (.inl e))⟩,
   ⟨fun _ m => (b.ok _ m).2.2.1,fun u a v c e q => b.sep u a v c q (.inr (.inr e))⟩,
   fun _ m => (b.ok _ m).2.2.2.1,fun _ m => (b.ok _ m).2.2.2.2.1,
   fun _ m => (b.ok _ m).2.2.2.2.2⟩

theorem linearBound (D : Data E s ps vs) (free : Free E All k) (hk : 5 ≤ k)
    (lin : Linear E) : s.length ≤ 3*removal ps.length + 2*vs.length := by
  obtain ⟨t,h,le⟩ := pack D.nd D.col
  have flat := plane D free hk lin
  have tr := h.board.tris flat D.labels D.row h.nd
  have bound := copiesBound h.board flat tr
  have cost := tr.cost ((removal_spec _).1 _ _ _ D.labels rfl bound)
  omega

/-- No external premise. The removal number depends only on p. -/
theorem incidenceBound (D : Data E s ps vs) (free : Free E All k) (hk : 5 ≤ k) :
    s.length ≤ 4*vs.length + 6*removal ps.length := by
  obtain ⟨rank,inj⟩ := ranking ps
  have half := halfSize D.nd (D.sys.halfKeep free (by omega) rank)
  have h := linearBound (D.filtered (keep E rank)) (free.restrictTo _) hk (D.linear rank inj)
  omega

theorem betaBound (feas : Feasible false n p k T) (hk : 5 ≤ k) :
    T ≤ 4*n + 6*removal p := by
  obtain ⟨_,_,_,A,_,_,_,mode,d,f,rfl,rfl,rfl⟩ := feas
  change A = All at mode
  subst A
  exact incidenceBound d f hk

theorem compare (opt : Maximum false n p k T) (best : InfiniteMax false n p I)
    (hk : 5 ≤ k) (hp : 2 ≤ p) (regime : removal p ≤ n) :
    2*n ≤ I ∧ I ≤ T ∧ T ≤ 10*n ∧ T ≤ 5*I := by
  have lo := best.2 _ (twinFeasible false n p p hp)
  have up := betaBound opt.1 hk
  exact ⟨lo,lowerInfinite opt best,by omega,by omega⟩

/-- External triangle removal interface. Counts each triangle once. There
are p vertices in each of the three parts. -/
def RemovalAt (j M : Nat) := ∀ (P : Type) (ps : List P) (G : Graph P), ps.Nodup →
  M*G.copies ps ≤ 27*(ps.length*(ps.length*ps.length)) →
    G.erase ps (ps.length*ps.length / j)

theorem scaleLimit (big : M*M ≤ p) : M*lim p ≤ 27*(p*(p*p)) := by
  have le : M ≤ p.sqrt := by
    apply Nat.le_of_not_gt
    intro small
    have := Nat.mul_le_mul small small
    have lt := Nat.lt_succ_sqrt p
    omega
  have sq := Nat.sqrt_le p
  have base : p.sqrt ≤ p := by
    by_cases e : p.sqrt=0
    · omega
    have := Nat.le_mul_of_pos_right p.sqrt (show 0 < p.sqrt by omega)
    omega
  have bound : M*(1+2*radius p) ≤ 27*p := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ le)
    unfold radius
    rw [show 1+2*(4*(p.sqrt+1))=9+8*p.sqrt by omega,Nat.mul_add,Nat.mul_left_comm p.sqrt 8]
    omega
  have eq : lim p = (1+2*radius p)*(p*p) := by
    unfold lim
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
    congr 1; ac_rfl
  rw [eq,← Nat.mul_assoc,← Nat.mul_assoc 27 p]
  exact Nat.mul_le_mul_right _ bound

theorem applyRemoval (input : RemovalAt j M) (big : M*M ≤ p) :
    removal p ≤ p*p/j := by
  apply (removal_spec _).2
  intro Q l G nd size few
  subst p
  exact input Q l G nd (Nat.le_trans (Nat.mul_le_mul_left M few) (scaleLimit big))

theorem window (opt : Maximum false n p k T) (best : InfiniteMax false n p I)
    (hk : 5 ≤ k) (hp : 2 ≤ p) (input : RemovalAt j M) (big : M*M ≤ p)
    (room : p*p ≤ j*n) (pos : 0 < j) :
    2*n ≤ I ∧ I ≤ T ∧ T ≤ 10*n ∧ T ≤ 5*I := by
  have cap := Nat.div_le_div_right room (c := j)
  rw [Nat.mul_div_cancel_left _ pos] at cap
  exact compare opt best hk hp (Nat.le_trans (applyRemoval input big) cap)
end Bridge.Clean.Fan
