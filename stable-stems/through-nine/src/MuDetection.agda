{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuDetection where

-- An order-eight bottom class cannot have a trivial composite with
-- the suspended coextension. Compare both cells before applying the
-- degree test in the second James stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import StableStems.Third using (third-stem)
open import LowMooreSource using (Coextension)
open import LowMooreAdjoint using (s)
open import MuSuspension using (Comparison₈; comparison; X; ι)
open import MuTransport using (ν₇; order)
import MuTransport
import MuDetectLift

private
  Y = Ω (S₊∙ 5)
  G = π'Gr 6 Y

module With (c : Coextension) (a : X →∙ Y)
  (nz : ¬ (pos 4 ℤ[ G ]· ∣ a ∘∙ ι ∣₂ ≡ 1π' 7)) where
  open Coextension c
  private
    module On (e : Comparison₈) where
      open MuTransport.With e c
      module D = MuDetectLift.On (third-stem 3) w ν₇ top order

      abstract
        nonzero : ¬ (∣ a ∘∙ s (s v) ∣₂ ≡ 1π' 11)
        nonzero q = D.nonzero (transport-map a)
          (λ p → nz (cong (pos 4 ℤ[ G ]·_) (sym (bottom a)) ∙ p))
          (through a ∙ q)

  abstract
    detects : ¬ (∣ a ∘∙ s (s v) ∣₂ ≡ 1π' 11)
    detects q = T.rec Empty.isProp⊥ (λ e → On.nonzero e q) comparison
