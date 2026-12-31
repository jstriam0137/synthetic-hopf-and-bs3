{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentySixthMatrix where

-- Full integral suspension matrices for stem twenty.
-- At S⁵, E₅ sends ((a,b,c),t) to ((16b,2c),0,t,0).
-- At S⁶, E₆ sends ((a,b),c,d,e) to (b,d) in C₄ × C₃.
-- The omitted components give C₃₂ × C₅ × C₃ in the kernel.
import TwentySixthSuspension as Matrix
open import TwentySixthMarked public using
  (twenty-five-five; twenty-six-six; generator; double; stabilizes; E)

open Matrix.With generator double public using
  (from-five; four; three; kernel; kernel-β)
  renaming (formula to from-six; chart to image)
