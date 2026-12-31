{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenUpperPassage where

-- The two successive James readings supply the extra coordinates
-- of the seventeenth diagonal. Their order makes the suspension
-- maps transparent in the resulting charts.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.Sigma using (≡-×; _×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.Range using (module Stem)
open import StableSecond using (second-stem)
open import BinaryFlagChart using (Bit; Four)
open import SeventeenRimColumns
open import SeventeenSecondParity using (restricted; module Line; cube-live)
open import SeventeenRimReadings using (lift-low)
import SeventeenRimReadings as Upper
import SeventeenSecondParity as Lower
import FifteenSquareLive
import ParityAndQuotient
import SuspensionComposition
open IsGroupHom

Stable = Stem.G 17 0
Five = DirProd Bit Four
Six = DirProd Bit Five
rise = compGroupHom E₁₆ double
from-fifteen = compGroupHom E₁₅ rise

module U = Upper.From FifteenSquareLive.nonzero
module D = Lower.From FifteenSquareLive.nonzero
line = Line.chart cube-live
open U public using () renaming (nonzero to first-live)
open D public using () renaming (nonzero to second-live)

module At (cover : isSurjective double)
    (cancel : (x : fst A₁₇) → isInKer double x → isInKer E₁₇ x) where
  module A = U.With cover cancel

  abstract
    surjects : isSurjective from-fifteen
    surjects y =
      let u , z , t = A.Split.lift y
      in T.rec T.squash₁ (λ { (v , q) → T.map
        (λ { (x , e) → x , cong (fst rise) e ∙ cong (fst double) q ∙ t })
        (Fifteen.exact v (sym (U.D.triangle v) ∙ cong (fst U.parity) q ∙ z)) }) (onto u)

    kernel : (x : fst A₁₅) → isInKer from-fifteen x → isInKer E₁₆ (fst E₁₅ x)
    kernel x p = U.unique _ (cancel _ p) (U.D.triangle _ ∙ Fifteen.suspends x)

    low : (x : fst A₁₅) → isInKer from-fifteen x → isInKer restricted x → isInKer E₁₅ x
    low x p q = D.unique _ (kernel x p) (Lower.D.triangle x ∙ q)

  module Given (e : GroupEquiv Four Stable) where
    thirty-four-seventeen : GroupEquiv Five A₁₇
    thirty-four-seventeen = compGroupEquiv (GroupEquivDirProd (second-stem 25) e)
      (invGroupEquiv A.Split.equiv)

    thirty-three-sixteen : GroupEquiv Six A₁₆
    thirty-three-sixteen = compGroupEquiv (GroupEquivDirProd line thirty-four-seventeen)
      (invGroupEquiv D.Split.equiv)

    private
      chart = fst thirty-four-seventeen
      z = GroupStr.1g (snd Four)

    abstract
      suspends : (x : fst Six) → fst E₁₆ (fst (fst thirty-three-sixteen) x) ≡
        fst chart (snd x)
      suspends (i , v) = cong snd (secEq (fst D.Split.equiv)
        (fst (fst line) i , fst chart v))

      stabilizes : (x : fst Five) → fst double (fst chart x) ≡ fst (fst e) (snd x)
      stabilizes (i , v) = cong snd (secEq (fst A.Split.equiv)
        (fst (fst (second-stem 25)) i , fst (fst e) v))

      first-mark : fst chart (fone , z) ≡ wη
      first-mark = cong (invEq (fst A.Split.equiv))
        (≡-× (sym U.detects) (pres1 (snd e) ∙ sym killed))
          ∙ retEq (fst A.Split.equiv) wη
        where
        killed : isInKer double wη
        killed = cong (fst (SuspensionComposition.iterate 34 17 1)) killed₁₇
          ∙ pres1 (snd (SuspensionComposition.iterate 34 17 1))

      second-mark : fst (fst thirty-three-sixteen) (fone , fzero , z) ≡ wη²
      second-mark = cong (invEq (fst D.Split.equiv))
        (≡-× (Line.value ∙ sym D.detects) (pres1 (snd thirty-four-seventeen) ∙ sym killed₁₆))
          ∙ retEq (fst D.Split.equiv) wη²

    module With (mono : isInjective E₁₅) where
      private
        abstract
          hit : T.∥ Σ[ x ∈ fst A₁₅ ] (isInKer from-fifteen x) × (¬ isInKer restricted x) ∥₁
          hit = T.map (λ { (v , t , p) → v , cong (fst rise) t
            ∙ cong (fst double) killed₁₆ ∙ pres1 (snd double) ,
            λ z → cube-live (sym p ∙ cong fst z) }) (lift-low FifteenSquareLive.nonzero)
        module R = ParityAndQuotient.At from-fifteen restricted Line.marked Line.cases
          surjects (λ x p q → mono x (low x p q)) hit

      lower : GroupEquiv Five A₁₅
      lower = compGroupEquiv (GroupEquivDirProd line e) (invGroupEquiv R.equiv)

      abstract
        stabilizes-low : (x : fst Five) → fst from-fifteen (fst (fst lower) x) ≡ fst (fst e) (snd x)
        stabilizes-low (i , v) = cong snd (secEq (fst R.equiv) (fst (fst line) i , fst (fst e) v))

        reads-low : (x : fst Five) → fst restricted (fst (fst lower) x) ≡ fst (fst line) (fst x)
        reads-low (i , v) = cong fst (secEq (fst R.equiv) (fst (fst line) i , fst (fst e) v))

        suspends-low : (x : fst Five) → fst E₁₅ (fst (fst lower) x) ≡
          fst (fst thirty-three-sixteen) (fst x , fzero , snd x)
        suspends-low x =
          let a = fst (fst lower) x
              y = fst E₁₆ (fst E₁₅ a)
          in sym (retEq (fst D.Split.equiv) (fst E₁₅ a))
             ∙ cong (invEq (fst D.Split.equiv))
               (≡-× (Lower.D.triangle a ∙ reads-low x)
                 (sym (retEq (fst A.Split.equiv) y)
                  ∙ cong (invEq (fst A.Split.equiv))
                    (≡-× (U.D.triangle _ ∙ Fifteen.suspends a ∙ sym (pres1 (snd (second-stem 25))))
                      (stabilizes-low x))))

        low-mark : fst E₁₅ (fst (fst lower) (fone , z)) ≡ wη²
        low-mark = suspends-low (fone , z) ∙ second-mark

    lower : isInjective E₁₅ → GroupEquiv Five A₁₅
    lower = With.lower
