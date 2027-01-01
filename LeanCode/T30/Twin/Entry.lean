module
meta import T30Reader
public import T30.Legal
public import T30.Price30
public import T30.Wide
public import T30.Forest
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
circuit30 "Entry.bin"
noncomputable section

def tw_step30 (t : Tables30) (s : Run30) : Run30 :=
  let v := s.tape
  let w := Nat.land v 65535
  let o := ones30 w
  let a := Nat.mul o 4294967295
  let bits := Nat.shiftLeft w 5
  let x := Nat.shiftRight v 32
  let x₁ := Nat.shiftRight x bits
  let x₂ := Nat.shiftRight x₁ bits
  let x₃ := Nat.shiftRight x₂ bits
  let code := Nat.land x₃ a
  let h : Hints30 := ⟨w, o, Nat.land x a, Nat.land x₁ a, Nat.land x₂ a, code⟩
  let p := up30 s.frontier o (Nat.shiftRight code 8) (Nat.land (Nat.shiftRight v 16) 15)
  let y := fill30 p a (Nat.land (Nat.shiftRight v 20) 15)
  let z := tw_branch30 t y h ⟨p.active, 0⟩
  let q := down30 (trim30 z) o (Nat.shiftRight code 20) (Nat.land (Nat.shiftRight v 24) 15)
  ⟨q, append30 s.archive z ⟨bits⟩, Nat.shiftRight x₃ bits, Nat.add s.slots w⟩

def tw_levels30 (t : Tables30) (d : Data30) (n : Nat) : Run30 :=
  Nat.rec (motive := fun _ => Run30) (start30 d) (fun _ s => tw_step30 t s) n

def tw_price30 (t : Tables30) (b : Size30) (d : Data30) (s : Run30) : Bill30 :=
  let packed := down30 (deaths30 s.archive) (ones30 s.slots) d.down b.compress
  let o := ones30 b.terms
  let a := Nat.mul o 4294967295
  let p := up30 packed o d.up b.expand
  let y := fill30 p a b.spread
  let bits := Nat.shiftLeft b.terms 5
  let x := d.bill
  let x₁ := Nat.shiftRight x bits
  let x₂ := Nat.shiftRight x₁ bits
  let x₃ := Nat.shiftRight x₂ bits
  tw_bill30 t y ⟨b.terms, o, Nat.land x a, Nat.land x₁ a, Nat.land x₂ a, Nat.land x₃ a⟩ ⟨p.active, 0⟩

-- Spreading and Beneš sorting of key/fee pairs against the supplied slice.

def tw_check30 (t : Tables30) (b : Size30) (d : Data30) : Nat :=
  let s := tw_levels30 t d b.levels
  let bill := tw_price30 t b d s
  Nat.lor (end30 s b.slots) (Nat.lor bill.bad (lookup30 b d bill.key))

def tw_forest30 (n : Nat) (t : Tables30) (b : Size30) (d : Data30) : Nat :=
  let roots : Run30 := ⟨fan30 n d.root, root30 0, d.tree, 0⟩
  let s := Nat.rec (motive := fun _ => Run30) roots (fun _ s => tw_step30 t s) b.levels
  let bill := tw_price30 t b d s
  Nat.lor (end30 s b.slots) (Nat.lor bill.bad (lookup30 b d bill.key))

def tw_checkWide (t : Tables30) (b : Size30) (d : Data30)
    (costs route stages cuts tape : Nat) : Nat :=
  let s := tw_levels30 t d b.levels
  let paid := trim30 {s.archive with active := s.archive.paid}
  let x := down30 paid (ones30 s.slots) route stages
  let initial := Nat.lor x.bad (Nat.xor x.active (mask30 (Nat.mul 32 cuts)))
  let f := payWide (faceTable30 costs) x tape cuts
  Nat.lor (tw_check30 t b d) (Nat.lor initial f)

end
