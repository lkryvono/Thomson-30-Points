module
meta import T30Reader
public import T30.Search

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure FoldHints30 where
  status : Nat
  faces : Nat
  lengths : Nat
  exchanges : Nat

structure FoldTable30 where
  totals : Nat
  weights : Nat
  base : Nat
  perFace : Nat

structure Charge30 where
  bad : Nat
  amount : Nat
  target : Nat
  keys : Nat

circuit30 "FoldBase.bin"
