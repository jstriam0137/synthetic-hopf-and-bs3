{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Cochains.MixedDoubleWallObservations where

-- Both unit observations of the actual stage17 product chart, after
-- observing its first nine layers in a uniform-loop coefficient space.
-- The receiving charts are the actual stage9 wall charts.  No H-space
-- or uniform-loop structure is required on the original coefficient X.

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List using (List; _∷_; length)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt*)
open import Cubical.HITs.Susp.Base using (Susp; north)
open import Hopf.Geometry.WallSuspensionModel using (WallSphere; chart; onConstants)
open import Hopf.Homotopy.RetractHomotopyNormalization using (UniformLoops)
import Hopf.Geometry.DoubleWallSections17 as Double
import Hopf.Geometry.WallSections9 as Sections9
import Hopf.Geometry.WallSectionPoles17 as Poles
import Hopf.Cochains.BoundedPostLaws9 as PostLaws
import Hopf.Geometry.DoubleWallLeftPole17 as OuterPole
import Hopf.Cochains.MixedSectionSpan17to9 as Observation
import Hopf.Cochains.MixedWallNaturality17to9 as Naturality
import Hopf.Geometry.WallModelMapEvaluation17 as Readback

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (reflexive : (p : Cell) → inclusive p p)
  (rank : Cell → ℕ) where

  module D = Double.Construction Cell proper inclusive weaken reflexive rank
  module C = D.C
  module W = D.W
  module S9 = Sections9.Construction Cell proper inclusive weaken reflexive rank
  module P = Poles.Construction Cell proper inclusive weaken reflexive rank
  module Outer = OuterPole.Construction Cell proper inclusive weaken reflexive rank
  module O = Observation.Construction Cell proper inclusive weaken reflexive rank
  module N = Naturality.Construction Cell proper inclusive weaken reflexive rank
  module Laws = PostLaws.Construction Cell proper inclusive weaken rank
  module RB = Readback.Construction Cell proper inclusive weaken reflexive rank
    using (module Coefficients)

  module Coefficients (X Y LoopType : Type ℓ) (loops : UniformLoops Y LoopType) (h : X → Y) where
    module TX = D.Target X
    module TY = S9.Target Y
    module Observe = O.Coefficients X Y h
    module BaseMap = RB.Coefficients X W.full X (C.const17 (W.holds W.full))
      using (mapReadback)

    AxisReady : W.Region → List W.FacetPair → Type (ℓ-suc ℓ)
    AxisReady b fs = W.AllClips
      (TY.Coefficients.CoefficientRoom b Y (C.const9 (W.holds b))) fs b

    module Left (f : W.FacetPair) (fs gs : List W.FacetPair)
      (allSolid : W.AllClips (W.AllClips TX.Solid gs) (f ∷ fs) W.full) where
      module Product = TX.Double (f ∷ fs) gs allSolid
        using (finalRoom; rightReady; rightSolid; doubleChart)
      module Pole = Outer.Target.First X f fs gs allSolid

      module Axis (b : W.Region) (high : W.Inclusion b (W.positive f)) (ready : AxisReady b gs) where
        module Coeff = TY.Coefficients b Y (C.const9 (W.holds b))

        toFull : W.Inclusion b W.full
        toFull p u = tt*

        constantBeta : (x : X) → Observe.after (W.holds b)
          (C.res17 toFull (C.const17 (W.holds W.full) x)) ≡ C.const9 (W.holds b) (h x)
        constantBeta = Laws.postConstant9 (W.holds b) h

        module Compare = N.Coefficients X Y h W.full b toFull X Y LoopType loops h
          (C.const17 (W.holds W.full)) (C.const9 (W.holds b)) constantBeta

        axisModel = Coeff.wallModel gs b (λ p u → u) ready

        intoCap : W.Inclusion (W.walls gs b) Pole.cap
        intoCap p u = (tt* , snd u) , high p (fst u)

        intoProduct : W.Inclusion (W.walls gs b) Product.finalRoom
        intoProduct p u = Pole.capInto p (intoCap p u)

        abstract
          observation : (g : Susp (WallSphere (length fs)) × WallSphere (length gs) → X) →
            Observe.after (W.holds (W.walls gs b))
              (C.res17 intoProduct (equivFun Product.doubleChart g)) ≡
            equivFun (chart axisModel) (λ z → h (g (north , z)))
          observation g =
            cong (Observe.after (W.holds (W.walls gs b)))
              (Pole.restrictedObservation17 (W.holds (W.walls gs b)) intoCap g
              ∙ cong (C.res17 (λ p u → fst (intoCap p u)))
                  (BaseMap.mapReadback gs W.full (λ p u → u) Product.rightReady
                    (λ z → g (north , z))))
            ∙ Compare.wallRestriction gs W.full b (λ p u → u) (λ p u → u) toFull
                (W.map-all-clips TX.coefficientFromSolid Product.rightSolid) ready
                (λ z → g (north , z))

    module Right (fs : List W.FacetPair) (f : W.FacetPair) (gs : List W.FacetPair)
      (allSolid : W.AllClips (W.AllClips TX.Solid (f ∷ gs)) fs W.full) where
      module Product = TX.Double fs (f ∷ gs) allSolid
        using (P; rho; rightRoom; finalRoom; rightReady; rightSolid; doubleChart; liftClips)
      module Pole = P.Target X W.full X (C.const17 (W.holds W.full))
      module OuterMap = RB.Coefficients X Product.rightRoom Product.P Product.rho
        using (mapReadback)

      innerReady = W.map-all-clips TX.coefficientFromSolid Product.rightSolid

      module Axis (b : W.Region) (high : W.Inclusion b (W.positive f)) (ready : AxisReady b fs) where
        module Coeff = TY.Coefficients b Y (C.const9 (W.holds b))

        intoCap : W.Inclusion b (W.clip W.full (W.positive f))
        intoCap p u = tt* , high p u
        intoRight : W.Inclusion b Product.rightRoom
        intoRight p u = Pole.positiveCapInto f gs W.full p (intoCap p u)

        abstract
          rawPole : (g : Susp (WallSphere (length gs)) → X) →
            C.res17 intoRight (Product.rho g) ≡ C.const17 (W.holds b) (g north)
          rawPole g =
            cong (C.res17 intoRight)
              (BaseMap.mapReadback (f ∷ gs) W.full (λ p u → u) Product.rightReady g)
            ∙ Pole.restrictedCapObservation f gs W.full (λ p u → u) innerReady
                (W.holds b) intoCap g
            ∙ C.res-constant17 intoCap (g north)

          coefficientBeta : (g : Susp (WallSphere (length gs)) → X) →
            Observe.after (W.holds b) (C.res17 intoRight (Product.rho g)) ≡
            C.const9 (W.holds b) (h (g north))
          coefficientBeta g = cong (Observe.after (W.holds b)) (rawPole g)
            ∙ Laws.postConstant9 (W.holds b) h (g north)

        module Compare = N.Coefficients X Y h Product.rightRoom b intoRight
          Product.P Y LoopType loops (λ g → h (g north)) Product.rho
          (C.const9 (W.holds b)) coefficientBeta

        axisModel = Coeff.wallModel fs b (λ p u → u) ready
        intoProduct : W.Inclusion (W.walls fs b) Product.finalRoom
        intoProduct = TX.T.clipped intoRight (W.wall-support fs)

        abstract
          observation : (g : WallSphere (length fs) × Susp (WallSphere (length gs)) → X) →
            Observe.after (W.holds (W.walls fs b))
              (C.res17 intoProduct (equivFun Product.doubleChart g)) ≡
            equivFun (chart axisModel) (λ x → h (g (x , north)))
          observation g =
            cong (λ s → Observe.after (W.holds (W.walls fs b)) (C.res17 intoProduct s))
              (OuterMap.mapReadback fs Product.rightRoom (λ p u → u)
                (Product.liftClips fs W.full Product.rightRoom
                  (λ p u → u) (λ p u → u) allSolid)
                (λ x y → g (x , y)))
            ∙ Compare.wallRestriction fs Product.rightRoom b
                (λ p u → u) (λ p u → u) intoRight
                (Product.liftClips fs W.full Product.rightRoom
                  (λ p u → u) (λ p u → u) allSolid)
                ready (λ x y → g (x , y))
