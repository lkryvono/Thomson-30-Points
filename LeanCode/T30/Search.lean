module
meta import T30Reader
public import T30.Base

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section

structure Size30 where
  levels : Nat
  slots : Nat
  terms : Nat
  compress : Nat
  expand : Nat
  spread : Nat
  logNet : Nat
  entries : Nat

structure Data30 where
  root : Nat
  tree : Nat
  down : Nat
  up : Nat
  bill : Nat
  price : Nat
  switches : Nat

structure Run30 where
  frontier : State30
  archive : State30
  tape : Nat
  slots : Nat

def mask30 (n : Nat) := Nat.sub (Nat.shiftLeft 1 n) 1
def ones30 (n : Nat) := Nat.div (mask30 (Nat.shiftLeft n 5)) 4294967295

-- Root columns are a parameter of the block proposition.
def root30 (x : Nat) : State30 :=
  ⟨Nat.land (Nat.shiftRight x 0) 4294967295,
   Nat.land (Nat.shiftRight x 32) 4294967295,
   Nat.land (Nat.shiftRight x 64) 4294967295,
   Nat.land (Nat.shiftRight x 96) 4294967295,
   Nat.land (Nat.shiftRight x 128) 4294967295,
   Nat.land (Nat.shiftRight x 160) 4294967295,
   Nat.land (Nat.shiftRight x 192) 4294967295,
   Nat.land (Nat.shiftRight x 224) 4294967295,
   Nat.land (Nat.shiftRight x 256) 4294967295,
   Nat.land (Nat.shiftRight x 288) 4294967295,
   Nat.land (Nat.shiftRight x 320) 4294967295,
   Nat.land (Nat.shiftRight x 352) 4294967295,
   Nat.land (Nat.shiftRight x 384) 4294967295,
   Nat.land (Nat.shiftRight x 416) 4294967295,
   Nat.land (Nat.shiftRight x 448) 4294967295,
   Nat.land (Nat.shiftRight x 480) 4294967295,
   Nat.land (Nat.shiftRight x 512) 4294967295,
   Nat.land (Nat.shiftRight x 544) 4294967295,
   Nat.land (Nat.shiftRight x 576) 4294967295,
   Nat.land (Nat.shiftRight x 608) 4294967295,
   Nat.land (Nat.shiftRight x 640) 4294967295,
   Nat.land (Nat.shiftRight x 672) 4294967295,
   Nat.land (Nat.shiftRight x 704) 4294967295,
   Nat.land (Nat.shiftRight x 736) 4294967295,
   Nat.land (Nat.shiftRight x 768) 4294967295,
   Nat.land (Nat.shiftRight x 800) 4294967295,
   Nat.land (Nat.shiftRight x 832) 4294967295,
   Nat.land (Nat.shiftRight x 864) 4294967295,
   Nat.land (Nat.shiftRight x 896) 4294967295,
   Nat.land (Nat.shiftRight x 928) 4294967295,
   Nat.land (Nat.shiftRight x 960) 4294967295,
   Nat.land (Nat.shiftRight x 992) 4294967295,
   Nat.land (Nat.shiftRight x 1024) 4294967295,
   Nat.land (Nat.shiftRight x 1056) 4294967295,
   Nat.land (Nat.shiftRight x 1088) 4294967295,
   Nat.land (Nat.shiftRight x 1120) 4294967295,
   Nat.land (Nat.shiftRight x 1152) 4294967295,
   Nat.land (Nat.shiftRight x 1184) 4294967295,
   Nat.land (Nat.shiftRight x 1216) 4294967295,
   Nat.land (Nat.shiftRight x 1248) 4294967295,
   4294967295, 0, 0, 0, 0⟩

def down30 (s : State30) (o bits n : Nat) : State30 :=
  Nat.rec (motive := fun _ => State30) s (fun i r =>
    slideDown30 r ⟨Nat.mul (Nat.land o (Nat.shiftRight bits i)) 4294967295, Nat.shiftLeft 32 i⟩) n

def up30 (s : State30) (o bits n : Nat) : State30 :=
  Nat.rec (motive := fun _ => State30) s (fun j r =>
    let i := Nat.sub n (Nat.succ j)
    slideUp30 r ⟨Nat.mul (Nat.land o (Nat.shiftRight bits i)) 4294967295, Nat.shiftLeft 32 i⟩) n

def fill30 (s : State30) (all n : Nat) : State30 :=
  Nat.rec (motive := fun _ => State30) s (fun i r =>
    spread30 r ⟨all, Nat.shiftLeft 32 i⟩) n

def step30 (t : Tables30) (s : Run30) : Run30 :=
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
  let z := branch30 t y h ⟨p.active, 0⟩
  let q := down30 (trim30 z) o (Nat.shiftRight code 20) (Nat.land (Nat.shiftRight v 24) 15)
  ⟨q, append30 s.archive z ⟨bits⟩, Nat.shiftRight x₃ bits, Nat.add s.slots w⟩

def start30 (d : Data30) : Run30 := ⟨root30 d.root, root30 0, d.tree, 0⟩

def levels30 (t : Tables30) (d : Data30) (n : Nat) : Run30 :=
  Nat.rec (motive := fun _ => Run30) (start30 d) (fun _ s => step30 t s) n

def price30 (t : Tables30) (b : Size30) (d : Data30) (s : Run30) : Bill30 :=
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
  bill30 t y ⟨b.terms, o, Nat.land x a, Nat.land x₁ a, Nat.land x₂ a, Nat.land x₃ a⟩ ⟨p.active, 0⟩

-- Spreading and Beneš sorting of key/fee pairs against the supplied slice.
def widen30 (k all x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) x (fun j r =>
    let d := Nat.shiftLeft 32 (Nat.sub k (Nat.succ j))
    let m := Nat.div all (Nat.succ (Nat.shiftLeft 1 d))
    Nat.land m (Nat.lor r (Nat.shiftLeft r d))) k

def swapNet30 (k o z x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) x (fun j r =>
    let i := Nat.min j (Nat.sub (Nat.add k k) (Nat.add j 2))
    let d := Nat.shiftLeft 64 i
    let m := Nat.div o (Nat.succ (Nat.shiftLeft 1 d))
    let shift := Bool.rec i (Nat.add i d) (Nat.ble k j)
    let sw := Nat.mul (Nat.land m (Nat.shiftRight z shift)) 18446744073709551615
    let diff := Nat.land sw (Nat.xor r (Nat.shiftRight r d))
    Nat.xor r (Nat.lor diff (Nat.shiftLeft diff d))) (Nat.sub (Nat.add k k) 1)

def lookup30 (b : Size30) (d : Data30) (key : Nat) : Nat :=
  let k := b.logNet
  let n := Nat.shiftLeft 1 k
  let a := mask30 (Nat.shiftLeft 64 k)
  let o := Nat.div a 18446744073709551615
  let fee := Nat.land (Nat.shiftRight d.bill (Nat.mul b.terms 96)) (mask30 (Nat.mul b.terms 32))
  let req := Nat.lor (widen30 k a key) (Nat.shiftLeft (widen30 k a fee) 29)
  let offset := Nat.shiftLeft (Nat.sub n b.entries) 6
  let x := swapNet30 k o d.switches (Nat.lor req (Nat.shiftLeft d.price offset))
  let tags := Nat.land o (Nat.shiftRight x 63)
  let wrong := Nat.land (Nat.xor x (Nat.shiftLeft x 64)) (Nat.mul (Nat.xor o tags) 9007199254740991)
  Nat.lor (Nat.sub (Nat.add b.terms b.entries) n) (Nat.lor (Nat.xor 1 (Nat.land tags 1)) wrong)

def end30 (s : Run30) (n : Nat) : Nat :=
  Nat.lor (Nat.lor s.frontier.active s.frontier.bad) (Nat.lor s.tape (Nat.xor s.slots n))

def check30 (t : Tables30) (b : Size30) (d : Data30) : Nat :=
  let s := levels30 t d b.levels
  let bill := price30 t b d s
  Nat.lor (end30 s b.slots) (Nat.lor bill.bad (lookup30 b d bill.key))

end
