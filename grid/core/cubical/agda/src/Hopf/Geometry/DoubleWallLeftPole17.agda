{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.DoubleWallLeftPole17 where

-- The actual double-wall chart restricted to the first positive cap.
-- This is an equality of complete stage17 cochains, with arbitrary
-- subsequent restrictions.  For the finite grid, positive means high,
-- so the unit input observes the raw north pole.

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List using (List; _∷_; length)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Susp.Base using (Susp; north)
open import Hopf.Geometry.WallSuspensionModel using (WallSphere; chart)
import Hopf.Geometry.DoubleWallSections17 as Double
import Hopf.Geometry.WallSectionPoles17 as Poles
import Hopf.Cochains.BoundedStageStability as Stability

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (reflexive : (p : Cell) → inclusive p p)
  (rank : Cell → ℕ) where

  module D = Double.Construction Cell proper inclusive weaken reflexive rank
  module C = D.C
  module W = D.W
  module P = Poles.Construction Cell proper inclusive weaken reflexive rank
  module Drop = Stability.Construction Cell proper inclusive weaken reflexive rank

  module Target (X : Type ℓ) where
    module T = D.Target X

    module First (f : W.FacetPair) (fs gs : List W.FacetPair)
      (allSolid : W.AllClips (W.AllClips T.Solid gs) (f ∷ fs) W.full) where

      module Product = T.Double (f ∷ fs) gs allSolid
      module Pole = P.Target X Product.rightRoom Product.P Product.rho

      ready = Product.liftClips (f ∷ fs) W.full Product.rightRoom
        (λ p u → u) (λ p u → u) allSolid

      cap : W.Region
      cap = W.clip Product.rightRoom (W.positive f)

      capInto : W.Inclusion cap Product.finalRoom
      capInto = Pole.positiveCapInto f fs Product.rightRoom

      abstract
        capObservation17 : (g : Susp (WallSphere (length fs)) × WallSphere (length gs) → X) →
          C.res17 capInto (equivFun Product.doubleChart g) ≡
          C.res17 (λ p u → fst u) (Product.rho (λ z → g (north , z)))
        capObservation17 g =
          cong (C.res17 capInto)
            (cong (λ model → equivFun (chart model) (λ x z → g (x , z)))
              Product.outerModelReadback)
          ∙ Pole.capObservation f fs Product.rightRoom (λ p u → u) ready
              (λ x z → g (x , z))

        restrictedObservation17 : (U : Cell → Type ℓ)
          (k : (p : Cell) → U p → W.holds cap p)
          (g : Susp (WallSphere (length fs)) × WallSphere (length gs) → X) →
          C.res17 (λ p u → capInto p (k p u)) (equivFun Product.doubleChart g) ≡
          C.res17 (λ p u → fst (k p u)) (Product.rho (λ z → g (north , z)))
        restrictedObservation17 U k g =
          sym (C.res-compose17 k capInto (equivFun Product.doubleChart g))
          ∙ cong (C.res17 k) (capObservation17 g)
          ∙ C.res-compose17 k (λ p u → fst u) (Product.rho (λ z → g (north , z)))

      module Restricted (U : Cell → Type ℓ)
        (k : (p : Cell) → U p → W.holds cap p) where
        module Stage = Drop.Target U X

        observe9 : C.Cochain17 (W.holds Product.finalRoom) X → C.Cochain9 U X
        observe9 s = Stage.drop17to9 (C.res17 (λ p u → capInto p (k p u)) s)

        coefficient9 : (WallSphere (length gs) → X) → C.Cochain9 U X
        coefficient9 h = Stage.drop17to9 (C.res17 (λ p u → fst (k p u)) (Product.rho h))

        abstract
          observation9 : (g : Susp (WallSphere (length fs)) × WallSphere (length gs) → X) →
            observe9 (equivFun Product.doubleChart g) ≡ coefficient9 (λ z → g (north , z))
          observation9 g = cong Stage.drop17to9 (restrictedObservation17 U k g)
