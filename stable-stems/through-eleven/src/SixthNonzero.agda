{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthNonzero where

-- The ε coordinate distinguishes two elements of the kernel on S⁵.
-- Only the ησ element can die on the next suspension.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Sum.Base as Sum using ()
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import SuspensionComposition using (iterate)
open import EleventhDescent using (A; B; E₅; E₆)
open import UnstableClient using (quaternionic)
open import SixthCriterion using (wν²)
open import ThreeByThree using (send; Period)
import SevenAlgebra
import SevenDescent as D
import NineWhitehead as N
import EtaTop as Q
import FifthImage
import SixthVanish
import PrimaryEpsilon
import PrimaryStable
import Epsilon
import SixthCriterion
open IsGroupHom

private
  X = π'Gr 14 (S₊∙ 4)
  module U = GroupStr (snd X)
  module V = GroupStr (snd Q.C)
  module W = GroupStr (snd A)
  E = iterate 14 3 1
  b = fst (iterate 13 5 1) PrimaryEpsilon.ε₆
  a = fst Q.post b

  abstract
    reads : (v : fst Q.B) → fst Q.read (fst Q.post v) ≡ fst D.upper v
    reads v = cong (fst Q.read) (sym (cong (fst Q.post v U.·_) (pres1 (snd Q.E₃)) ∙ U.·IdR _))
      ∙ cong (fst D.upper) (cong fst (retEq (fst (quaternionic 13)) (v , 1π' 14)))

    compare : (x y : fst X) → fst E x ≡ fst E y → fst Q.read x ≡ fst Q.read y
    compare x y p = GroupTheory.·CancelR Q.C (V.inv (fst Q.read y))
      (cong (fst Q.read x V.·_) (sym (presinv (snd Q.read) y)) ∙ sym (pres· (snd Q.read) x (U.inv y))
        ∙ Q.kills (x U.· U.inv y) (pres· (snd E) x (U.inv y)
          ∙ cong₂ W._·_ p (presinv (snd E) y) ∙ W.·InvR _) ∙ sym (V.·InvR _))

lift : fst A
lift = fst E a

abstract
  order : Period 2 A lift
  order = send {n = 2} (compGroupHom Q.post E) b (SevenAlgebra.source b)

  live : ¬ isInKer E₅ lift
  live p = T.rec isProp⊥ (Sum.rec
    (λ r → Epsilon.nonzero (sym PrimaryStable.generator
      ∙ cong (fst N.W.E) (sym (reads b) ∙ Q.kills a r) ∙ pres1 (snd N.W.E)))
    (λ r → Epsilon.distinct (sym PrimaryStable.generator
      ∙ cong (fst N.W.E) (sym (reads b) ∙ compare a (fst Q.post N.bottom) r
        ∙ reads N.bottom ∙ N.desuspend) ∙ N.agree ∙ N.L.E-ση)))
    (FifthImage.kernel lift p)

  marked : fst E₅ lift ≡ wν²
  marked = T.rec (S.squash₂ _ _) (Sum.rec (λ p → Cubical.Data.Empty.rec (live p)) (λ p → p))
    (transport (SixthCriterion.kernel (fst E₅ lift)) (SixthVanish.three b))

  nonzero : ¬ (wν² ≡ 1π' 17)
  nonzero p = live (marked ∙ p)
