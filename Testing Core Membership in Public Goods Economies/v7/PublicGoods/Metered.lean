import PublicGoods.EnvelopeBits
set_option autoImplicit false
namespace PublicGoods.Exact.Bits
variable {n k b d : ℕ}

structure Meter where
  answer : Bool
  calls : ℕ
  volume : ℕ
  verified : Bool
  deriving Repr

def stop (answer : Bool) : Meter := ⟨answer,0,0,true⟩

def bill (b : ℕ) {L : Job d} (t : Ticket L) (r : Meter) : Meter :=
  ⟨r.answer,r.calls+1,r.volume+bits d L.length b,shortCheck b L t && r.verified⟩

def loopLP (f : Provider) (b : ℕ) (D : Data n k) (a : QV n) : ℕ → List (Fin n) → Meter
  | 0, _ => stop true
  | m+1, ids =>
    let g := f (gainJob D a a ids)
    bill (gainWidth n b) g <|
      if 0 < g.z then stop false
      else
        let p := f (priceJob D ids g.x)
        let w := decode (grid D ids g.x) p
        let r := f (packJob ids w g.x)
        bill (pb n k b) p <| bill (rb n k b) r <|
          if 0 < -r.z then loopLP f b D a m (nextIds r.x) else stop true

def reduceLP (f : Provider) (b : ℕ) (D : Data n k) (a : QV n) : Meter :=
  let z := f (floorJob D a)
  bill (floorWidth n b) z <|
    if z.z < 0 then stop false
    else
      let g := f (gainJob D a 1 (List.finRange n))
      bill (gainWidth n b) g <|
        if 0 < g.z then stop false else loopLP f b D a n (List.finRange n)

def Within (q v : ℕ) (r : Meter) := r.calls ≤ q ∧ r.volume ≤ v ∧ r.verified = true

theorem Within.relax {q v q' v' : ℕ} {r : Meter} (h : Within q v r)
    (hq : q ≤ q') (hv : v ≤ v') : Within q' v' r := ⟨h.1.trans hq,h.2.1.trans hv,h.2.2⟩

theorem Within.pay {L : Job d} {q v m : ℕ} {r : Meter} {f : Provider}
    (h : Within q v r) (hf : Standard f) (hl : Budgeted L m b) :
    Within (q+1) (v+bits d m b) (bill b (f L) r) := by
  obtain ⟨_,_,ht,hb⟩ := hl.reply hf
  exact ⟨Nat.add_le_add_right h.1 _,Nat.add_le_add h.2.1 hb,Bool.and_eq_true_iff.mpr ⟨ht,h.2.2⟩⟩

theorem done (v : Bool) : Within 0 0 (stop v) := ⟨le_rfl,le_rfl,rfl⟩

end PublicGoods.Exact.Bits
