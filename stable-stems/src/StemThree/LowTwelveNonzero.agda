{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemThree.LowTwelveNonzero where

-- The fixed low EM tower gives an actual mod-two obstruction to 12f=0.
-- Its only separate geometric ingredient is the degree-24 span theorem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc; fone)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Homotopy.Group.Base using (π'Gr; π'Gr≅πGr; 1π')
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.FiniteEMLifting as Lift
import HopfInvariantOne.Geometry.FiniteEMPointedSphereLifts as Lifts
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
import HopfInvariantOne.Geometry.SphericalCoefficientEvaluation as Read
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Evaluation
import HopfInvariantOne.Geometry.SuspendedSqWitness as Witness
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import StemThree.LowFirstStage as First
import StemThree.LowSecondStage as Second
import StemThree.LowThirdStage as Third
import StemThree.LowObservationExpressions as W
import StemThree.LowTowerDetection as Detection
import StemThree.OffDegreeProjection as Injective
import StemThree.TwoPrimaryReadout as Algebra
import StemThree.SphericalModTwoReadout as Coefficient

module At (r : First.Stage.R.RealizationData) (s : Second.At.Stage.R.RealizationData r)
  (span : Third.At.Span24 r s) where
  module I = First.I using (observations; module S)
  module F = First.Stage.R.Chosen r using (observations; module S)
  module S = Second.At r using (degree; module Stage)
  module G = S.Stage.R.Chosen s using (observations; module S)
  module T = Third.At r s using (module Realize)
  module Last = T.Realize span using (exists; module Last)
  module D = Detection.At r s using (twice; module Initial; module Double; module DoubleAgain)
  module R = Reps.At {ℓ-zero} 21 using (cl; natural)
  module E = Evaluation.Evaluation ℤ/2 21 using (evaluate)
  private
    first-off : (j : Fin 3) → ¬ (First.degree j ≡ 24)
    first-off (0 , _) = <→≢ (3 , refl)
    first-off (1 , _) = <→≢ (2 , refl)
    first-off (suc (suc _) , _) = <→≢ (0 , refl)
    second-off : (j : Fin 3) → ¬ (S.degree j ≡ 24)
    second-off (0 , _) = <→≢ (3 , refl)
    second-off (1 , _) = <→≢ (1 , refl)
    second-off (suc (suc _) , _) = <→≢ (0 , refl)
    module P0 = Injective.At I.observations 21 (λ _ → <→≢ (3 , refl)) using (injective)
    module P1 = Injective.At F.observations 21 first-off using (injective)
    module P2 = Injective.At G.observations 21 second-off using (injective)
    H0 : Group₀
    H0 = AbGroup→Group (πAb 21 (S₊∙ 20))
    H1 : Group₀
    H1 = AbGroup→Group (πAb 21 I.S.next)
    H2 : Group₀
    H2 = AbGroup→Group (πAb 21 F.S.next)
    H3 : Group₀
    H3 = AbGroup→Group (πAb 21 G.S.next)
    module A1 = AbGroupStr (πAb 21 I.S.next .snd)
    module A2 = AbGroupStr (πAb 21 F.S.next .snd)

  module On (f : S₊∙ 23 →∙ S₊∙ 20)
    (witness : Witness.Witness (cofib∙ (f .fst)) 20 4 (16 , refl)) where
    private
      module Finish (t : Last.Last.RealizationData)
        (u : Lift.Coordinates.LiftData I.observations f)
        (v : Lift.Coordinates.LiftData F.observations (u .fst ∘∙ D.twice))
        (w : Lift.Coordinates.LiftData G.observations (v .fst ∘∙ D.twice)) where
        module Step1 = D.Initial f witness (u .fst) (u .snd) using (detects)
        module Step2 = D.Double (u .fst) (v .fst) (v .snd) using (detects)
        module Step3 = D.DoubleAgain span t (v .fst) (w .fst) (w .snd) using (c; detects)
        nz : ¬ (Cubical.Cohomology.EilenbergMacLane.Base.coHomFun∙ 23 (w .fst) Step3.c ≡ Cubical.Cohomology.EilenbergMacLane.Base.0ₕ∙ 23)
        nz = Step3.detects (Step2.detects Step1.detects)
        abstract
          certificate : Σ[ e ∈ AbGroupHom (πAb 21 G.S.next) ℤ/2 ]
            e .fst (R.cl {X = G.S.next} (w .fst)) ≡ fone
          certificate = Coefficient.readout 21 {X = G.S.next} (w .fst) Step3.c nz
          evaluator : AbGroupHom (πAb 21 G.S.next) ℤ/2
          evaluator = certificate .fst
          value : evaluator .fst (R.cl {X = G.S.next} (w .fst)) ≡ fone
          value = certificate .snd
        pu : πAbMap 21 I.S.projection .fst (R.cl {X = I.S.next} (u .fst)) ≡ R.cl {X = S₊∙ 20} f
        pu = R.natural {X = I.S.next} {Y = S₊∙ 20} I.S.projection (u .fst) ∙ cong (R.cl {X = S₊∙ 20}) (u .snd)
        qv : πAbMap 21 F.S.projection .fst (R.cl {X = F.S.next} (v .fst)) ≡ pos 2 ℤ[ H1 ]· R.cl {X = I.S.next} (u .fst)
        qv = R.natural {X = F.S.next} {Y = I.S.next} F.S.projection (v .fst) ∙ cong (R.cl {X = I.S.next}) (v .snd)
          ∙ Lifts.At.double-class F.observations 21 (u .fst)
          ∙ sym (cong (A1._+_ (R.cl {X = I.S.next} (u .fst))) (A1.+IdR (R.cl {X = I.S.next} (u .fst))))
        rw : πAbMap 21 G.S.projection .fst (R.cl {X = G.S.next} (w .fst)) ≡ pos 2 ℤ[ H2 ]· R.cl {X = F.S.next} (v .fst)
        rw = R.natural {X = G.S.next} {Y = F.S.next} G.S.projection (w .fst) ∙ cong (R.cl {X = F.S.next}) (w .snd)
          ∙ Lifts.At.double-class G.observations 21 (v .fst)
          ∙ sym (cong (A2._+_ (R.cl {X = F.S.next} (v .fst))) (A2.+IdR (R.cl {X = F.S.next} (v .fst))))
        abstract
          finish : ¬ (pos 12 ℤ[ H0 ]· R.cl {X = S₊∙ 20} f ≡ AbGroupStr.0g (πAb 21 (S₊∙ 20) .snd))
          finish = Algebra.At.twelve-nonzero H0 H1 H2 H3
            (πAbMap 21 I.S.projection) (πAbMap 21 F.S.projection) (πAbMap 21 G.S.projection)
            P0.injective P1.injective P2.injective
            (R.cl {X = S₊∙ 20} f) (R.cl {X = I.S.next} (u .fst))
            (R.cl {X = F.S.next} (v .fst)) (R.cl {X = G.S.next} (w .fst))
            pu qv rw evaluator value

    abstract
      loop-nonzero : ¬ (pos 12 ℤ[ H0 ]· R.cl {X = S₊∙ 20} f ≡ AbGroupStr.0g (πAb 21 (S₊∙ 20) .snd))
      loop-nonzero killed = PT.rec isProp⊥ (λ t →
        PT.rec isProp⊥ (λ u →
          PT.rec isProp⊥ (λ v →
            PT.rec isProp⊥ (λ w → Finish.finish t u v w killed)
              (Lifts.At.doubled G.observations 21 (v .fst)))
            (Lifts.At.doubled F.observations 21 (u .fst)))
          (Lifts.At.off I.observations 21 f (λ _ → <→≢ (2 , refl)))) Last.exists

      nonzero : ¬ (pos 12 ℤ[ π'Gr 22 (S₊∙ 20) ]· ST.∣ f ∣₂ ≡ 1π' 23)
      nonzero killed = loop-nonzero
        (sym (homPresℤ· (Iso.fun (π'Gr≅πGr 22 (S₊∙ 20) .fst) , π'Gr≅πGr 22 (S₊∙ 20) .snd) ST.∣ f ∣₂ (pos 12))
          ∙ cong (Iso.fun (π'Gr≅πGr 22 (S₊∙ 20) .fst)) killed
          ∙ IsGroupHom.pres1 (π'Gr≅πGr 22 (S₊∙ 20) .snd))
