{-# OPTIONS --safe --cubical --syntactic-equality=1 #-}
module Hopf.Geometry.WallSectionPoles9 where

-- The first positive cap of the actual wall chart observes its north
-- pole.  Further restrictions use their literal inclusion maps.  This
-- theorem does not claim those further restrictions are equivalences.

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List using (List; _∷_; length)
open import Cubical.HITs.Susp.Base
open import Hopf.Cochains.SectionPullback
open import Hopf.Cochains.PullbackConstants
open import Hopf.Cochains.SuspensionDescent
open import Hopf.Geometry.WallSuspensionModel using (WallSphere; chart; onConstants)
import Hopf.Cochains.SuspensionDescentPoles as Poles
import Hopf.Geometry.WallSections9 as Sections
import Hopf.Cochains.BoundedCochains as Core

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (reflexive : (p : Cell) → inclusive p p)
  (rank : Cell → ℕ) where

  module S = Sections.Construction Cell proper inclusive weaken reflexive rank
    using (module W; module Target)
  module C = Core.Construction Cell proper inclusive weaken rank
    using (Cochain9; res9; res-compose9)
  module W = S.W
  open W

  module Target (X : Type ℓ) (ambient : Region) (P : Type ℓ)
    (rho : P → C.Cochain9 (holds ambient) X) where

    module T = S.Target X
      using (Sec; restrict; coverSquare; coverPullback; wallComparison; module Coefficients)
    module Coeff = T.Coefficients ambient P rho
      using (CoefficientRoom; comparisonsFromCoefficient; coefficientAt; wallModel; wallReference)
    open T using (restrict; coverSquare; coverPullback)

    module Step (f : FacetPair) (fs : List FacetPair) (b : Region)
      (j : Inclusion b ambient)
      (hb : AllClips Coeff.CoefficientRoom fs b)
      (hp : AllClips Coeff.CoefficientRoom fs (clip b (positive f)))
      (hn : AllClips Coeff.CoefficientRoom fs (clip b (negative f))) where

      bp = clip b (positive f)
      bn = clip b (negative f)
      cp = positive-cover fs b f
      cn = negative-cover fs b f
      jp : Inclusion bp b
      jp p u = fst u
      comparison = T.wallComparison fs bp b jp
        (Coeff.comparisonsFromCoefficient fs bp b jp hp hb)

      rightRestriction : isEquiv (restrict (rightIn cp))
      rightRestriction = snd
        (compEquiv
          (pullbackMap {lb = restrict (overlapLeft cp)} {rb = restrict (overlapRight cp)}
            (restrict (leftIn cp)) (restrict (rightIn cp)) (coverSquare cp) , coverPullback cp)
          (compEquiv (isoToEquiv (pullbackSwapIso
            (restrict (overlapLeft cp)) (restrict (overlapRight cp))))
            (pullbackProjectionEquiv
              (restrict (overlapRight cp)) (restrict (overlapLeft cp)) comparison)))

      referencePositive : P → T.Sec (positive-step fs b f)
      referencePositive p = restrict (λ q u → j q (fst u)) (rho p)

      positiveGood : isEquiv referencePositive
      positiveGood = isEquiv[equivFunA≃B∘f]→isEquiv[f]
        referencePositive (restrict (rightIn cp) , rightRestriction)
        (Coeff.coefficientAt bp (all-clips-here hp) (λ p u → j p (fst u)))

      previous = Coeff.wallModel fs bn (λ p u → j p (fst u)) hn
      module D = Descent
        (restrict (leftIn cn)) (restrict (rightIn cn))
        (restrict (overlapLeft cn)) (restrict (overlapRight cn))
        (coverSquare cn) (coverPullback cn) (Coeff.wallReference (f ∷ fs) b j)
        positiveGood (Coeff.coefficientAt bn (all-clips-here hn) (λ p u → j p (fst u)))
        (chart previous) (onConstants previous)
        using (suspensionModel; pullbackChart; compareEnds)
      module Pole = Poles.Poles
        (restrict (leftIn cn)) (restrict (rightIn cn))
        (restrict (overlapLeft cn)) (restrict (overlapRight cn))
        (coverSquare cn) (coverPullback cn) (Coeff.wallReference (f ∷ fs) b j)
        positiveGood (Coeff.coefficientAt bn (all-clips-here hn) (λ p u → j p (fst u)))
        (chart previous) (onConstants previous)
        using (leftObservation)

      model = Coeff.wallModel (f ∷ fs) b j (clips-step hb hp hn)

      modelStep : chart model ≡ D.suspensionModel
      modelStep = equivEq refl

      capInto : Inclusion bp (walls (f ∷ fs) b)
      capInto p u = leftIn cn p (rightIn cp p u)

      capReference : P → T.Sec bp
      capReference p = restrict (λ q u → j q (fst u)) (rho p)

      capCoefficient : P ≃ T.Sec bp
      capCoefficient = capReference ,
        Coeff.coefficientAt bp (all-clips-here hp) (λ p u → j p (fst u))

      abstract
        capObservation : (g : Susp (WallSphere (length fs)) → P)
          → restrict capInto (equivFun (chart model) g) ≡ capReference (g north)
        capObservation g =
          sym (C.res-compose9 (rightIn cp) (leftIn cn) (equivFun (chart model) g))
          ∙ cong (restrict (rightIn cp))
              (cong (restrict (leftIn cn)) (cong (λ e → equivFun e g) modelStep)
                ∙ Pole.leftObservation g)

        decodedNorth : (g : Susp (WallSphere (length fs)) → P)
          → invEq capCoefficient (restrict capInto (equivFun (chart model) g)) ≡ g north
        decodedNorth g = cong (invEq capCoefficient) (capObservation g)
          ∙ retEq capCoefficient (g north)

        restrictedCapObservation : (U : Cell → Type ℓ)
          (k : (p : Cell) → U p → holds bp p)
          (g : Susp (WallSphere (length fs)) → P)
          → C.res9 (λ p u → capInto p (k p u)) (equivFun (chart model) g)
            ≡ C.res9 k (capReference (g north))
        restrictedCapObservation U k g =
          sym (C.res-compose9 k capInto (equivFun (chart model) g))
          ∙ cong (C.res9 k) (capObservation g)

    positiveCapInto : (f : FacetPair) (fs : List FacetPair) (b : Region)
      → Inclusion (clip b (positive f)) (walls (f ∷ fs) b)
    positiveCapInto f fs b p u =
      leftIn (negative-cover fs b f) p (rightIn (positive-cover fs b f) p u)

    abstract
      capObservation : (f : FacetPair) (fs : List FacetPair) (b : Region)
        (j : Inclusion b ambient)
        (ready : AllClips Coeff.CoefficientRoom (f ∷ fs) b)
        (g : Susp (WallSphere (length fs)) → P)
        → restrict (positiveCapInto f fs b)
            (equivFun (chart (Coeff.wallModel (f ∷ fs) b j ready)) g)
          ≡ restrict (λ p u → j p (fst u)) (rho (g north))
      capObservation f fs b j (clips-step hb hp hn) g =
        Step.capObservation f fs b j hb hp hn g

      restrictedCapObservation : (f : FacetPair) (fs : List FacetPair) (b : Region)
        (j : Inclusion b ambient)
        (ready : AllClips Coeff.CoefficientRoom (f ∷ fs) b)
        (U : Cell → Type ℓ) (k : (p : Cell) → U p → holds (clip b (positive f)) p)
        (g : Susp (WallSphere (length fs)) → P)
        → C.res9 (λ p u → positiveCapInto f fs b p (k p u))
            (equivFun (chart (Coeff.wallModel (f ∷ fs) b j ready)) g)
          ≡ C.res9 k (restrict (λ p u → j p (fst u)) (rho (g north)))
      restrictedCapObservation f fs b j (clips-step hb hp hn) U k g =
        Step.restrictedCapObservation f fs b j hb hp hn U k g
