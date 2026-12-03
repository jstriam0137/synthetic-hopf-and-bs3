{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorDetectedSecondarySquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.MilnorSourceTransfer as Transfer
import HopfInvariantOne.Algebra.SecondaryHitProjection as Hit
import HopfInvariantOne.Algebra.WangBigradedOperations as O
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as H
import HopfInvariantOne.Algebra.DetectedSecondarySquare as Natural

module At {S T U V : AbGroup ℓ-zero} (d : AbGroupHom S T) (e : AbGroupHom U V) (s : AbGroupEquiv S (O.At.Source 0))
  (u : AbGroupEquiv U (O.At.Source 0)) (v : AbGroupEquiv V (O.At.Target 0)) (z : U .fst)
  (read : u .fst .fst z ≡ H.class 4) (hit : v .fst .fst (e .fst z) ≡ O.At.expected 0)
  (square : Natural.Square {S = S} {T = T} {U = U} {V = V} d e) where
  private
    module M = Natural.Square square
    module F = Transfer.At {S = S} {T = U} s u M.source M.point M.detects using (image-unit)
    module G = Hit.At {S = S} {T = T} {U = U} {V = V} {A = O.At.Source 0} {B = O.At.Target 0} d e M.source M.target M.commutes s u v (H.class 4) (O.At.expected 0) z read hit F.image-unit using (observation; value)
  open G public
