{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixLowStableZero where

-- The two adjacent cofiber terms in [Σ⁴ Cη,S⁶] die upon
-- stabilization. Keep both statements at a common target S²⁵.
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import SuspensionComposition using (iterate)
open import SuspensionThrough using (split)
import IndexedSuspensions as I
open import FourteenthSixDescent using (A₆; E₆)
open import FourteenthOctonion using (from-seven)
open import FourteenthUpper using (descend-six)
open import FourteenStable using (vanishes)
import TwelfthStable
open IsGroupHom

abstract
  twelve : (x : π' 18 (S₊∙ 6)) → isInKer (iterate 17 5 19) x
  twelve x = isContr→isProp (TwelfthStable.stable 11) _ _

  step-ten : (x : fst A₆) → isInKer (iterate 19 5 10) x
  step-ten x = I.Classes.unpack 29 15 _ _ (split 19 5 1 9 x)
    ∙ T.rec (ST.squash₂ _ _) (λ { (w , p) → sym p ∙ vanishes w }) (descend-six x)

  fourteen : (x : fst A₆) → isInKer (iterate 19 5 19) x
  fourteen x = I.Classes.unpack 38 24 _ _ (split 19 5 10 9 x)
    ∙ cong (fst (iterate 29 15 9)) (step-ten x) ∙ pres1 (snd (iterate 29 15 9))
