{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenEtaIdentity where

-- The composite through the twelfth and ninth stems is the
-- homomorphism sending any primitive binary lift to μη².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (discreteΣ)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Relation.Nullary using (Discrete; EquivPresDiscrete; ¬_; yes; no)
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import MuClassification using (C₂; Candidate; exists)
open import NineClassification using (stable)
open import MuProduct using (Nine; Eleven; μη²; by-η²; module EtaSquaredPlane)
open import EleventhDescent using (A)
open import ElevenToNine using (read; test)
open import ElevenEtaResidue using (unit; value; odd; even; from-primary)
open import ElevenEtaComparison using (nonzero)
open import ElevenSixths using (SixthRoot; roots₆)
open import ThreeByThree using (Period)
open import ChosenCharts using (All)
import ElevenFive
import NineSplitting
import ElevenQuadratic as Q
import ElevenAttaching as C
import ElevenJamesResidue as R

private
  module X = GroupStr (snd Eleven)
  module Y = GroupStr (snd A)

  abstract
    discrete : Discrete (fst A)
    discrete = T.rec isPropDiscrete (λ u →
      EquivPresDiscrete (fst u) (discreteΣ (discreteΣ discreteFin (λ _ → discreteFin))
        (λ _ → discreteFin))) ElevenFive.classified

  module At (c : Candidate) where
    module F = EtaSquaredPlane c
    e = fst (stable c)
    abstract
      identify : (y : fst Nine) → value ≡ fst by-η² y → value ≡ μη²
      identify y t = ℤ/2-elim {A = λ b → value ≡ F.read b → value ≡ μη²}
        (λ p → Empty.rec (nonzero p)) (λ p → p) (snd (snd (invEq e y)))
        (t ∙ cong (fst by-η²) (sym (secEq e y)) ∙ F.action (invEq e y))

abstract
  identity : value ≡ μη²
  identity = T.rec2 (X.is-set _ _) (λ c r → At.identify c
    (fst (fst NineSplitting.stable) (fst read (fst r))) (sym (unit r))) exists roots₆

  generator : (x : fst A) → ¬ Period 252 A x → fst test x ≡ μη²
  generator x p = odd x p ∙ identity

-- These are actual nullhomotopies, not truncated existence proofs.
from-nulls : Q.Null → C.Null → All
from-nulls p q = from-primary nonzero (Q.With.x p) (C.With.x q)
  (Q.With.full-order-at-two p) (R.detects-three _ (C.With.spans q))
