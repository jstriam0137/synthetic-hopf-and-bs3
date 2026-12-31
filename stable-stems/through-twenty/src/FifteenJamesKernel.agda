{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenJamesKernel where

-- The James map from S³ detects all two-torsion in degree eighteen.
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import StemSeven.TorsionTransfer using (inverse)
open import ThirdJamesMark using (module L)
open import ThreeByThree using (Period)
open import ReflectingJamesReadout using (james; comparison)
open import FifteenCirclePrimes using (G)
import FifteenFirstSuspension as First
import FourteenFifthBounds as Bound
import JamesTest
import JamesNinthColumn
import BinaryEHPKernel

H = L.H james 16

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module J = JamesNinthColumn.On h p
  private module E = BinaryEHPKernel.At.On (S₊∙ 2) (S₊∙ 4) h J.D.X.j (λ _ → refl) 15
  module K = E.With J.Cancellation.cancel 1 1 Bound.five using (cancel)
  abstract
    cancel : (x : fst G) → isInKer (L.H h 16) x → Period 2 G x → x ≡ 1π' 18
    cancel = K.cancel First.zero (inverse 3 2 2 1 refl)

abstract
  cancel : (x : fst G) → isInKer H x → Period 2 G x → x ≡ 1π' 18
  cancel x r t = T.rec (S.squash₂ _ _) (λ p → On.cancel james p x r t) comparison
