{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenthBinaryBound where

-- The only possible contribution from S⁵ to the binary quotient is
-- ν composed with the marked 2-primary generator of the eleventh stem.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetQuotients as Q
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; image-surjection; image-via)
open import EighthClassification using (Klein)
open import FourteenthDescent using (Stable)
open import FourteenthUpper using (from-five; residues-from-five)
open import FourteenthCriterion using (EvenImage; quotient)
open import FourteenQuaternionicImage using (from-four)
open import FourteenQuaternionicAxis using (νd)
open import KappaIndependence using (projection; residues)
import FourteenQuaternionicAxis as Axis
import FifthJamesDescent as James

read = compGroupHom from-five projection
private
  module A = GroupStr (snd residues)
  two : (x : fst Stable) → pos 2 ℤ[ residues ]· fst projection x ≡ A.1g
  two x = cong (fst projection x A.·_) (A.·IdR _) ∙ A.·InvR _
  module Low = Axis.ModTwo projection two
  module D = James.ModTwo read (λ x → two (fst from-five x))

abstract
  cases : (x : π' 19 (S₊∙ 5)) →
    T.∥ (fst read x ≡ A.1g) ⊎ (fst read x ≡ fst projection νd) ∥₁
  cases x = T.map (λ { (v , t) → Sum.map (sym t ∙_) (sym t ∙_) (Low.cases v) }) (D.descend x)

  small : ImageBound 2 (fst read)
  small = image-via (fst read) (fst (compGroupHom from-four projection)) D.descend Low.bound

  upper : Bound 8 (fst residues)
  upper = image-surjection (fst projection) Q.[]surjective (residues-from-five 2 small)

  even : isInKer projection νd → EvenImage
  even p x = T.rec (A.is-set _ _) (Sum.rec (λ t → t) (_∙ p)) (cases x)

classify : isInKer projection νd → GroupEquiv Klein residues
classify p = quotient (even p)
