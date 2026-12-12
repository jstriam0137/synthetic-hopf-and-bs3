{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FourthDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
import HopfInvariantOne.Geometry.SphericalCoefficientEvaluation as Read
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Evaluation

private
  module MooreThirty where
    -- If every pullback to the Moore cone has zero Sq¹, a spherical
    -- detection cannot come from an element killed by 2 times 15.
    open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
    open import Cubical.Data.Empty using (isProp⊥)
    open import Cubical.Data.Fin.Base using (fone; fzero≠fone)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
    open import Cubical.Homotopy.Group.Base using (π'Gr≅πGr; ∙Π; ∙Π∘∙; 1Π)
    open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
    import HopfInvariantOne.Geometry.SphericalInitialLifts as Spherical
    import HopfInvariantOne.Geometry.CofiberCounit as Cof
    import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
    import HopfInvariantOne.Geometry.MooreFundamentalSquare as Moore
    open import StemThree.TwoPrimaryReadout using (multiply)

    private
      d = Spherical.Initial.twice 25
      module M = Cof.PointedArrow d using (Cofiber; quotient)
      module R = Reps.At {ℓ-zero} 25 using (model; cl; representative)
      module E = Evaluation.Evaluation ℤ/2 25 using (evaluate)
      module S = Sphere.Top 27 using (nonzero→generator; read; read-one; read-zero)
      Z₂ : Group₀
      Z₂ = AbGroup→Group ℤ/2

    module At (X : Pointed₀) (a : coHomRed 27 ℤ/2 X)
      (vanish : (m : M.Cofiber →∙ X) → SqRed⁺ 27 1 (coHomFun∙ 27 m a) ≡ 0ₕ∙ 28) where
      private
        module H = AbGroupStr (πAb 25 X .snd)
        G : Group₀
        G = AbGroup→Group (πAb 25 X)
        read = E.evaluate {X = X} a
        cl = R.cl {X = X}
        sphere-id = idfun∙ (S₊∙ 27)

        twice : (v : S₊∙ 27 →∙ X) → cl (v ∘∙ d) ≡ pos 2 ℤ[ G ]· cl v
        twice v = cong cl (∙Π∘∙ 26 sphere-id sphere-id v ∙ cong₂ ∙Π (∘∙-idˡ v) (∘∙-idˡ v))
          ∙ IsGroupHom.pres· (π'Gr≅πGr 26 X .snd) ST.∣ v ∣₂ ST.∣ v ∣₂
          ∙ sym (cong (H._+_ (cl v)) (H.+IdR (cl v)))

        kills : (v : S₊∙ 27 →∙ X) → read .fst (cl v) ≡ fone → ¬ (v ∘∙ d ≡ 1Π)
        kills v one null = Moore.At.detects 25 (coHomFun∙ 27 m a) bottom (vanish m)
          where
          m : M.Cofiber →∙ X
          m = Cof.cofiber-extension∙ (d .fst) (pt X) (v .fst) (λ x → cong (λ f → f .fst x) (sym null))
          bottom : ¬ (coHomFun∙ 27 M.quotient (coHomFun∙ 27 m a) ≡ 0ₕ∙ 27)
          bottom p = fzero≠fone (sym S.read-zero ∙ cong S.read (sym p)
            ∙ cong S.read (Exact.Functor.compose ℤ/2 27 M.quotient m a
              ∙ Exact.Functor.homotopy ℤ/2 27 (m ∘∙ M.quotient) v (λ _ → refl) a)
            ∙ sym (Read.At.evaluate 25 v a) ∙ one)

        detects : (v : S₊∙ 27 →∙ X) → read .fst (cl v) ≡ fone → ¬ (pos 2 ℤ[ G ]· cl v ≡ H.0g)
        detects v one killed = PT.rec isProp⊥ (kills v one)
          (Iso.fun ST.PathIdTrunc₀Iso (isoFunInjective (R.model X) _ _
            (twice v ∙ killed ∙ sym (IsGroupHom.pres1 (π'Gr≅πGr 26 X .snd)))))

      abstract
        nonzero : (w : S₊∙ 27 →∙ X) → ¬ (coHomFun∙ 27 w a ≡ 0ₕ∙ 27) → ¬ (pos 30 ℤ[ G ]· cl w ≡ H.0g)
        nonzero w nz killed = PT.rec isProp⊥ (λ { (v , p) → detects v
          (cong (read .fst) p ∙ homPresℤ· read (cl w) (pos 15)
            ∙ cong (pos 15 ℤ[ Z₂ ]·_) one)
          (cong (pos 2 ℤ[ G ]·_) p ∙ sym (multiply G (cl w) 2 15) ∙ killed) })
          (R.representative X (pos 15 ℤ[ G ]· cl w))
          where
          one : read .fst (cl w) ≡ fone
          one = Read.At.evaluate 25 w a ∙ cong S.read (S.nonzero→generator _ nz) ∙ S.read-one

-- Adapted from StemThree.LowTwelveNonzero for the seventh stem.

-- For the fourth obstruction we supply lower lifts for T₃ and T₆.
-- Comparison is a condition on H²⁸ of the second observation fibre.
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc; fone)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'Gr≅πGr; 1π')
import HopfInvariantOne.Geometry.FiniteEMLifting as Lift
import HopfInvariantOne.Geometry.FiniteEMPointedSphereLifts as Lifts
import HopfInvariantOne.Geometry.SuspendedSqWitness as Witness
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import StemSeven.HighFirstStage as First
import StemSeven.HighSecondStage as Second
import StemSeven.HighThirdStage as Third
import StemSeven.HighObservationExpressions as W
import StemSeven.HighTowerDetection as Detection
import StemThree.OffDegreeProjection as Injective
import StemSeven.FourthArithmetic as Algebra

import StemSeven.EleventhRestriction as Test
import StemSeven.EleventhClosure as E11
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.SteenrodLayerRealization as Real

module At (r : First.Stage.R.RealizationData) (s : Second.At.Stage.R.RealizationData r)
  (span : Third.At.Span28 r s) where
  module I = First.I using (observations; module S)
  module F = First.Stage.R.Chosen r using (observations; module S)
  module S = Second.At r using (degree; module Stage)
  module G = S.Stage.R.Chosen s using (observations; module S; module C; layer-generator)
  module T = Third.At r s using (module Realize)
  module Last = T.Realize span using (exists; module Last)
  module D = Detection.At r s using (twice; module Initial; module Double; module DoubleAgain)
  module R = Reps.At {ℓ-zero} 25 using (cl; natural)
  module E = Evaluation.Evaluation ℤ/2 25 using (evaluate)
  private
    first-off : (j : Fin 4) → ¬ (First.degree j ≡ 28)
    first-off (0 , _) = <→≢ (7 , refl)
    first-off (1 , _) = <→≢ (6 , refl)
    first-off (2 , _) = <→≢ (4 , refl)
    first-off (suc (suc (suc _)) , _) = <→≢ (0 , refl)
    second-off : (j : Fin 4) → ¬ (S.degree j ≡ 28)
    second-off (0 , _) = <→≢ (7 , refl)
    second-off (1 , _) = <→≢ (5 , refl)
    second-off (2 , _) = <→≢ (4 , refl)
    second-off (suc (suc (suc _)) , _) = <→≢ (0 , refl)
    module P0 = Injective.At I.observations 25 (λ _ → <→≢ (7 , refl)) using (injective)
    module P1 = Injective.At F.observations 25 first-off using (injective)
    module P2 = Injective.At G.observations 25 second-off using (injective)
    H0 : Group₀
    H0 = AbGroup→Group (πAb 25 (S₊∙ 20))
    H1 : Group₀
    H1 = AbGroup→Group (πAb 25 I.S.next)
    H2 : Group₀
    H2 = AbGroup→Group (πAb 25 F.S.next)
    H3 : Group₀
    H3 = AbGroup→Group (πAb 25 G.S.next)
    module A1 = AbGroupStr (πAb 25 I.S.next .snd)
    module A2 = AbGroupStr (πAb 25 F.S.next .snd)

  module TestAt = Test.At G.S.projection
  private
    module Z = E11.At G.C.Cofiber G.layer-generator
    LiftAt : Fin 3 → Type₀
    LiftAt j = Σ[ a ∈ coHomRed (E11.degree j) ℤ/2 G.S.next ]
      LES.Sequence.connecting G.S.projection ℤ/2 (E11.degree j) .fst a ≡ Z.columns j
  Data : Type₀
  Data = Σ[ lower ∈ LiftAt fzero ] Σ[ middle ∈ LiftAt (fsuc fzero) ] TestAt.Comparison

  module On (data₀ : Data) (f : S₊∙ 27 →∙ S₊∙ 20)
    (witness : Witness.Witness (cofib∙ (f .fst)) 20 8 (12 , refl)) where
    private
      module Finish (t : Last.Last.RealizationData)
        (u : Lift.Coordinates.LiftData I.observations f)
        (v : Lift.Coordinates.LiftData F.observations (u .fst ∘∙ D.twice))
        (w : Lift.Coordinates.LiftData G.observations (v .fst ∘∙ D.twice)) where
        module Step1 = D.Initial f witness (u .fst) (u .snd) using (detects)
        module Step2 = D.Double (u .fst) (v .fst) (v .snd) using (detects)
        module Step3 = D.DoubleAgain span t (v .fst) (w .fst) (w .snd) using (c; detects)
        nz : ¬ (Cubical.Cohomology.EilenbergMacLane.Base.coHomFun∙ 27
          (w .fst) Step3.c ≡ Cubical.Cohomology.EilenbergMacLane.Base.0ₕ∙ 27)
        nz = Step3.detects (Step2.detects Step1.detects)
        lifts : (j : Fin 3) → LiftAt j
        lifts (0 , _) = data₀ .fst
        lifts (1 , _) = data₀ .snd .fst
        lifts (suc (suc _) , _) = Step3.c , t .snd fzero
        module TestClass = TestAt.On G.layer-generator (λ j → lifts j .fst) (λ j → lifts j .snd)
        module Obstruction = MooreThirty.At G.S.next Step3.c (TestClass.restrict (data₀ .snd .snd))
        pu : πAbMap 25 I.S.projection .fst (R.cl {X = I.S.next} (u .fst)) ≡ R.cl {X = S₊∙ 20} f
        pu = R.natural {X = I.S.next} {Y = S₊∙ 20} I.S.projection (u .fst) ∙ cong (R.cl {X = S₊∙ 20}) (u .snd)
        qv : πAbMap 25 F.S.projection .fst (R.cl {X = F.S.next} (v .fst)) ≡ pos 2 ℤ[ H1 ]· R.cl {X = I.S.next} (u .fst)
        qv = R.natural {X = F.S.next} {Y = I.S.next} F.S.projection (v .fst) ∙ cong (R.cl {X = I.S.next}) (v .snd)
          ∙ Lifts.At.double-class F.observations 25 (u .fst)
          ∙ sym (cong (A1._+_ (R.cl {X = I.S.next} (u .fst))) (A1.+IdR (R.cl {X = I.S.next} (u .fst))))
        rw : πAbMap 25 G.S.projection .fst (R.cl {X = G.S.next} (w .fst)) ≡ pos 2 ℤ[ H2 ]· R.cl {X = F.S.next} (v .fst)
        rw = R.natural {X = G.S.next} {Y = F.S.next} G.S.projection (w .fst) ∙ cong (R.cl {X = F.S.next}) (w .snd)
          ∙ Lifts.At.double-class G.observations 25 (v .fst)
          ∙ sym (cong (A2._+_ (R.cl {X = F.S.next} (v .fst))) (A2.+IdR (R.cl {X = F.S.next} (v .fst))))
        abstract
          finish : ¬ (pos 120 ℤ[ H0 ]· R.cl {X = S₊∙ 20} f ≡ AbGroupStr.0g (πAb 25 (S₊∙ 20) .snd))
          finish = Algebra.At.limit H0 H1 H2 H3
            (πAbMap 25 I.S.projection) (πAbMap 25 F.S.projection) (πAbMap 25 G.S.projection)
            P0.injective P1.injective P2.injective
            (R.cl {X = S₊∙ 20} f) (R.cl {X = I.S.next} (u .fst))
            (R.cl {X = F.S.next} (v .fst)) (R.cl {X = G.S.next} (w .fst))
            pu qv rw (Obstruction.nonzero (w .fst) nz)

    abstract
      loop-nonzero : ¬ (pos 120 ℤ[ H0 ]· R.cl {X = S₊∙ 20} f ≡ AbGroupStr.0g (πAb 25 (S₊∙ 20) .snd))
      loop-nonzero killed = PT.rec isProp⊥ (λ t →
        PT.rec isProp⊥ (λ u →
          PT.rec isProp⊥ (λ v →
            PT.rec isProp⊥ (λ w → Finish.finish t u v w killed)
              (Lifts.At.doubled G.observations 25 (v .fst)))
            (Lifts.At.doubled F.observations 25 (u .fst)))
          (Lifts.At.off I.observations 25 f (λ _ → <→≢ (6 , refl)))) Last.exists

      nonzero : ¬ (pos 120 ℤ[ π'Gr 26 (S₊∙ 20) ]· ST.∣ f ∣₂ ≡ 1π' 27)
      nonzero killed = loop-nonzero
        (sym (homPresℤ· (Iso.fun (π'Gr≅πGr 26 (S₊∙ 20) .fst) , π'Gr≅πGr 26 (S₊∙ 20) .snd) ST.∣ f ∣₂ (pos 120))
          ∙ cong (Iso.fun (π'Gr≅πGr 26 (S₊∙ 20) .fst)) killed
          ∙ IsGroupHom.pres1 (π'Gr≅πGr 26 (S₊∙ 20) .snd))
