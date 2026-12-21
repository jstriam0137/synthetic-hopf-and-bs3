{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenthSevenDescent where

-- The marked square accounts for the entire extra summand from S⁸.
-- The ν² boundary now gives this dichotomy for every stable class.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import FourteenthDescent using (Stable)
open import FourteenthOctonion using (A₇; from-seven; Covered; module G)
open import MarkedSigmaSquare using (value; twice-σ²)
import FourteenthOctonion as Oct
import StemSeven.TorsionTransfer as Transfer
import DeltaWhitehead
open IsGroupHom

private
  twice = Transfer.Torsion.scale Stable (π'-comm 28 {A = S₊∙ 16}) 2

  abstract
    lift-double : (x : fst Stable) → Covered x →
      Σ[ y ∈ fst A₇ ] fst from-seven (pos 2 ℤ[ A₇ ]· y) ≡ pos 2 ℤ[ Stable ]· x
    lift-double x (y , p) = y , homPresℤ· from-seven y (pos 2) ∙ sym (Sum.rec
      (cong (fst twice))
      (λ q → cong (fst twice) q ∙ pres· (snd twice) value (fst from-seven y)
        ∙ cong (G._· fst twice (fst from-seven y)) twice-σ² ∙ G.·IdL _) p)

abstract
  cover : (x : fst Stable) → T.∥ Covered x ∥₁
  cover x = T.map (λ { (v , t) → subst Covered t (Oct.cover v) }) (DeltaWhitehead.onto x)

  doubles : (x : fst Stable) → isInIm from-seven (pos 2 ℤ[ Stable ]· x)
  doubles x = T.map (λ { (v , p) → pos 2 ℤ[ A₇ ]· v , p }) (T.map (lift-double x) (cover x))
