import Plateau
set_option autoImplicit false
namespace Bridge.Clean
variable {o : Bool} {n p k T q U b : Nat}

theorem floorBase (hn : 0 < n) (hk : 3 ≤ k) (bb : b*b ≤ n)
    (opt : Maximum false n p k T) (hp : 0 < p) (h : p ≤ 12*b) :
    Result false n p k T 160 := by
  apply vertexBase opt hn hp (by decide)
  rcases (opt.1.col hk).2 with e|e
  · omega
  have r := Nat.mul_le_mul h h
  rw [Nat.mul_mul_mul_comm] at r
  have g := Nat.mul_le_mul_left (32*n) (Nat.le_trans r (Nat.mul_le_mul_left _ bb))
  have z : T ≤ 80*n := by
    apply Nat.mul_self_le_mul_self_iff.mp
    apply Nat.le_trans (Nat.le_trans e g)
    rw [Nat.mul_mul_mul_comm 32 n, Nat.mul_mul_mul_comm 80  n]
    exact Nat.mul_le_mul_right _ (by decide)
  omega

/-- The normalized objective strictly improves at each nonterminal reduction. -/
theorem improve (big : 12*b < p) (size : q*4 < p) (high : 4*T < 4*U+T) :
    T^4 * (q+b) ≤ U^4 * (p+b) := by
  have mass := Nat.pow_le_pow_left (show 3*T ≤ 4*U by omega) 4
  rw [Nat.mul_pow,Nat.mul_pow] at mass
  have scale : 4^4*(q+b) ≤ 3^4*(p+b) := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^4 by decide)
  rw [← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ mass)
  rw [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_left_comm (3^4)]
  exact Nat.mul_le_mul_left _ scale

/-- A winning subbudget, with no logarithmic loss in the normalized objective. -/
def Winner (o : Bool) (n p k T b : Nat) : Prop :=
  ∃ q U, 0 < q ∧ q ≤ p ∧ Maximum o n q k U ∧ Result o n q k U 160 ∧
    T^4 * (q+b) ≤ U^4 * (p+b)

theorem findWinner (hn : 0 < n) (hp : 0 < p) (opt : Maximum o n p k T)
    (base : ∀ r W, 0 < r → r ≤ 12*b → Maximum o n r k W → Result o n r k W 160) :
    Winner o n p k T b := by
  induction p using Nat.strongRecOn generalizing T with
  | ind p ih =>
    have done : Result o n p k T 160 → Winner o n p k T b :=
      fun good => ⟨p,T,hp,Nat.le_refl _,opt,good,Nat.le_refl _⟩
    by_cases small : p ≤ 12*b
    · exact done (base p T hp small opt)
    obtain ⟨M,best,e⟩ := alternative o n p k hn hp
    have eq := Nat.le_antisymm (opt.2 M best.1) (best.2 T opt.1)
    subst M
    rcases e with r|⟨q,U,size,win,high⟩
    · exact done r
    have pos : 0 < q := by
      have a := win.1.area
      by_cases h : q = 0
      · rw [h,Nat.zero_mul] at a; omega
      omega
    have step := improve (Nat.lt_of_not_ge small) size high
    obtain ⟨r,W,pr,le,wr,ok,key⟩ := ih q (by omega) pos win
    refine ⟨r,W,pr,by omega,wr,ok,?_⟩
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q+b by omega)
    rw [Nat.mul_right_comm (T^4),Nat.mul_right_comm (W^4)]
    apply Nat.le_trans (Nat.mul_le_mul_right _ step)
    rw [Nat.mul_right_comm (U^4)]
    exact Nat.mul_le_mul_right _ key

theorem winnerAny (hn : 0 < n) (hp : 0 < p) (opt : Maximum o n p k T) :
    Winner o n p k T 0 := findWinner hn hp opt (by intros; omega)

theorem winnerOffset (hn : 0 < n) (hp : 0 < p) (opt : Maximum false n p k T)
    (hk : 3 ≤ k) (bb : b*b ≤ n) : Winner false n p k T b :=
  findWinner hn hp opt (fun _ _ h le m => floorBase hn hk bb m h le)

/-- The downstream estimate sees only regular systems, including their actual
label count. It need not prove regularity at the target budget. -/
def Test (o : Bool) (n p k : Nat) (F : Nat → Nat) : Prop :=
  ∀ (Q W : Type) (E : Edge Q W) (A : Q → Q → Prop)
    (s : Rows Q W) (l : List Q) (r : List W) (a M : Nat),
    Mode o A → Data E s l r → Free E A k → l.length ≤ p →
    Regular s Prod.fst l a M → Regular s Prod.snd r n M → s.length^4 ≤ F l.length

theorem Winner.transfer {F : Nat → Nat} (win : Winner o n p k T b)
    (scale : ∀ i, 0 < i → i ≤ p → F i * (p+b) ≤ F p * (i+b))
    (test : Test o n p k F) : T^4 ≤ 160^4 * F p := by
  obtain ⟨r,W,pr,rp,_,⟨Q,V,E,A,s,l,v,a,M,mode,d,f,_,cost,lr,L,R⟩,key⟩ := win
  have lp := Nat.le_trans lr rp
  have c := Nat.pow_le_pow_left cost 4
  rw [Nat.mul_pow] at c
  have bound := Nat.le_trans c (Nat.mul_le_mul_left _ (test Q V E A s l v a M mode d f lp L R))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < r+b by omega)
  apply Nat.le_trans key
  apply Nat.le_trans (Nat.mul_le_mul_right _ bound)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (scale _ L.size.1 lp)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right lr b)))
end Bridge.Clean
