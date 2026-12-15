{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineJamesComparison where

-- The degree-twelve column is the pure summand. Its source and target
-- are identified by an odd multiplier after the choice of coordinates.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.AbGroup.Base using (AbGroup→Group)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Data.Int.Base using (pos)
open import NineJamesPowers using (sextic)
open import StemSeven.WordCoordinates using (encode)
open import JamesRestriction using (V)
open import CohomologyCoordinates
import StemSeven.LoopPower as L
import StemSeven.RimRunClasses as James
import BouquetCohomology as BC
import MixedProduct as P
import MixedExtension as M
import FiveVanish as Vanish
import NineJamesCoordinates as Coordinates
import NineJamesCoefficient as Coefficient
import NineJamesBouquet as Bouquet
import ColumnComparison as Columns
import OddJames
open import Cubical.Functions.Embedding using (isEmbedding)
import JamesRestriction as J

module On (h : James.U →∙ James.V) (p : James.Agreement h)
  (A : AbGroup ℓ-zero) (two : (x : fst A) →
    pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) where
  private
    module B = BC.On (fst h) A
    module R = Coordinates.On A
    module C = Coefficient.On.Coefficients h p A two
    module F = P.On V A 12

    source : (coHomK-ptd 12 →∙ EM∙ A 12) ≃ B.source 12
    source = compEquiv (realize 12 L.cubic (EM∙ A 12) , R.V₁₂)
      (S.map F.include , F.pure (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
        (sym (OddJames.On.sphere A 2 10)) (Vanish.On.degree A 2)))

    square : (f : coHomK-ptd 12 →∙ EM∙ A 12) →
      B.column 12 (fst source f) ≡ realize 12 (sextic ∘ fst encode) (EM∙ A 12) f
    square f = cong S.∣_∣₂ (M.On.Constant.pure A 12 (fst h) (fst f ∘ L.cubic)) ∙ C.degree-twelve f

  abstract
    twelve : isEquiv (B.column 12)
    twelve = rCancelIsEquiv (B.column 12) (fst source)
      (subst isEquiv (sym (funExt square)) R.U₁₂) (snd source)

    below : B.Below 13
    below = ((fst (B.assemble (Columns.On.columns h p A two)) , B.odd 5) , twelve) , B.odd 6

    comparison : isEmbedding (J.Extend.compare A 13 (fst h))
    comparison = Bouquet.On.embedding (fst h) A 13 below
