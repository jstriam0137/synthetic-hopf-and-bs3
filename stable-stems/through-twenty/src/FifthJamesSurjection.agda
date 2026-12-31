{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthJamesSurjection where

-- The fourth- and third-stage estimates lose a factor of sixteen.
-- The bottom-cell comparison removes this factor integrally.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isInKer; isSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.JamesResidual using (module Cokernel)
open import StemSeven.JamesReading using (module M)
open import FourteenthFiniteJames using (module V; sixteen)
open import FifthImageCancellation using (module Cancel)
open import FifthJamesDescent using (C; E)

private
  module B = Cokernel V.realize (π'-comm 17 {A = S₊∙ 5})
  abstract
    bottom : (x : π' 18 (S₊∙ 4)) → isInKer B.project (fst E x)
    bottom x = B.kills _ T.∣ fst (M.Q.A→B 17) x , V.realize-bottom x ∣₁

    killed : (x : fst C) → pos 16 ℤ[ B.Q ]· fst B.project x ≡ GroupStr.1g (snd B.Q)
    killed x = sym (homPresℤ· B.project x (pos 16)) ∙ B.kills _ (sixteen x)

abstract
  onto : isSurjective V.realize
  onto x = B.kernel x (Cancel.cancel B.project bottom 4 killed x)
