{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.DoubleObstruction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Pushout.Base using (cofib∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
import StemSeven.SquareObservations as First
import StemSeven.SecondClass as Second

private
  module DoubleReadout where
    -- Adapted from StemThree.LowTwelveNonzero for the seventh stem.

    -- An actual Sq⁸ witness on the cofiber of S¹⁶ → S⁹ rules out
    -- annihilation by twice any odd integer.
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat using (ℕ; suc; _·_)
    open import Cubical.Data.Nat.Order using (<→≢)
    open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc; fone)
    open import Cubical.Data.Empty using (⊥; isProp⊥)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.Algebra.AbGroup.Base
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.Group.Base using (Group₀)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    import Cubical.Cohomology.EilenbergMacLane.Base
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'Gr≅πGr; 1π')
    import HopfInvariantOne.Geometry.FiniteEMLifting as Lift
    import HopfInvariantOne.Geometry.FiniteEMPointedSphereLifts as Lifts
    import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
    import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
    import HopfInvariantOne.Geometry.SphericalCoefficientEvaluation as Read
    import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Evaluation
    import HopfInvariantOne.Geometry.SuspendedSqWitness as Witness
    open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
    import StemSeven.NinthRelation as W
    import StemSeven.DoubleDetection as Detection
    import StemThree.OffDegreeProjection as Injective
    import StemSeven.DoubleArithmetic as Algebra
    import StemThree.SphericalModTwoReadout as Coefficient

    module At (r : First.Stage.R.RealizationData) (s : Second.At.Realization r) where
      module I = First.I using (observations; module S)
      module F = First.Stage.R.Chosen r using (observations; module S)
      module D = Detection.At r s using (twice; r9; module Initial; module Double)
      module R = Reps.At {ℓ-zero} 14 using (cl; natural)
      module E = Evaluation.Evaluation ℤ/2 14 using (evaluate)
      private
        first-off : (j : Fin 4) → ¬ (First.degree j ≡ 17)
        first-off (0 , _) = <→≢ (7 , refl)
        first-off (1 , _) = <→≢ (6 , refl)
        first-off (2 , _) = <→≢ (4 , refl)
        first-off (suc (suc (suc _)) , _) = <→≢ (0 , refl)
        module P0 = Injective.At I.observations 14 (λ _ → <→≢ (7 , refl)) using (injective)
        module P1 = Injective.At F.observations 14 first-off using (injective)
        H0 : Group₀
        H0 = AbGroup→Group (πAb 14 (S₊∙ 9))
        H1 : Group₀
        H1 = AbGroup→Group (πAb 14 I.S.next)
        H2 : Group₀
        H2 = AbGroup→Group (πAb 14 F.S.next)
        module A1 = AbGroupStr (πAb 14 I.S.next .snd)
      module On (f : S₊∙ 16 →∙ S₊∙ 9)
        (witness : Witness.Witness (cofib∙ (f .fst)) 9 8 (1 , refl))
        (m : ℕ) (odd : pos m ℤ[ ℤGroup/ 2 ]· fone ≡ fone) where
        private
          module Finish
            (u : Lift.Coordinates.LiftData I.observations f)
            (v : Lift.Coordinates.LiftData F.observations (u .fst ∘∙ D.twice)) where
            module Step1 = D.Initial f witness (u .fst) (u .snd) using (detects)
            module Step2 = D.Double (u .fst) (v .fst) (v .snd) using (detects)
            nz : ¬ (Cubical.Cohomology.EilenbergMacLane.Base.coHomFun∙ 16
              (v .fst) D.r9 ≡ Cubical.Cohomology.EilenbergMacLane.Base.0ₕ∙ 16)
            nz = Step2.detects Step1.detects
            abstract
              certificate : Σ[ e ∈ AbGroupHom (πAb 14 F.S.next) ℤ/2 ]
                e .fst (R.cl {X = F.S.next} (v .fst)) ≡ fone
              certificate = Coefficient.readout 14 {X = F.S.next} (v .fst) D.r9 nz
              evaluator : AbGroupHom (πAb 14 F.S.next) ℤ/2
              evaluator = certificate .fst
              value : evaluator .fst (R.cl {X = F.S.next} (v .fst)) ≡ fone
              value = certificate .snd
            pu : πAbMap 14 I.S.projection .fst (R.cl {X = I.S.next} (u .fst)) ≡ R.cl {X = S₊∙ 9} f
            pu = R.natural {X = I.S.next} {Y = S₊∙ 9} I.S.projection (u .fst) ∙ cong (R.cl {X = S₊∙ 9}) (u .snd)
            qv : πAbMap 14 F.S.projection .fst (R.cl {X = F.S.next}
              (v .fst)) ≡ pos 2 ℤ[ H1 ]· R.cl {X = I.S.next} (u .fst)
            qv = R.natural {X = F.S.next} {Y = I.S.next} F.S.projection (v .fst) ∙ cong (R.cl {X = I.S.next}) (v .snd)
              ∙ Lifts.At.double-class F.observations 14 (u .fst)
              ∙ sym (cong (A1._+_ (R.cl {X = I.S.next} (u .fst))) (A1.+IdR (R.cl {X = I.S.next} (u .fst))))
            abstract
              finish : ¬ (pos (m · 2) ℤ[ H0 ]· R.cl {X = S₊∙ 9} f ≡ AbGroupStr.0g (πAb 14 (S₊∙ 9) .snd))
              finish = Algebra.At.nonzero H0 H1 H2
                (πAbMap 14 I.S.projection) (πAbMap 14 F.S.projection)
                P0.injective P1.injective
                (R.cl {X = S₊∙ 9} f) (R.cl {X = I.S.next} (u .fst))
                (R.cl {X = F.S.next} (v .fst)) pu qv evaluator value m odd

        abstract
          loop-nonzero : ¬ (pos (m · 2) ℤ[ H0 ]· R.cl {X = S₊∙ 9} f ≡ AbGroupStr.0g (πAb 14 (S₊∙ 9) .snd))
          loop-nonzero killed = PT.rec isProp⊥ (λ u →
              PT.rec isProp⊥ (λ v → Finish.finish u v killed)
                (Lifts.At.doubled F.observations 14 (u .fst)))
              (Lifts.At.off I.observations 14 f (λ _ → <→≢ (6 , refl)))

          nonzero : ¬ (pos (m · 2) ℤ[ π'Gr 15 (S₊∙ 9) ]· ST.∣ f ∣₂ ≡ 1π' 16)
          nonzero killed = loop-nonzero
            (sym (homPresℤ· (Iso.fun (π'Gr≅πGr 15 (S₊∙ 9) .fst) , π'Gr≅πGr 15 (S₊∙ 9) .snd) ST.∣ f ∣₂ (pos (m · 2)))
              ∙ cong (Iso.fun (π'Gr≅πGr 15 (S₊∙ 9) .fst)) killed
              ∙ IsGroupHom.pres1 (π'Gr≅πGr 15 (S₊∙ 9) .snd))

open import Cubical.Foundations.Equiv using (fiber; _≃_)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Nat.Base using (ℕ; _·_)
open import Cubical.Data.Nat.Order using (isProp≤; ≤-refl)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp.Base using (north)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import StemThree.QuaternionicSuspension using (literal-is-pointed)
import HopfInvariantOne.Geometry.SuspendedSqWitness as W
import HopfInvariantOne.Geometry.IteratedTopSquare as Iter

import StemSeven.SqEight as Sq

private G = π'Gr 15 (S₊∙ 9)

-- A stable-stage witness suffices. The intermediate realizations,
-- first lift and doubled lift all stay inside propositional truncation.
abstract
  stable : (f : S₊∙ 16 →∙ S₊∙ 9)
    → W.Witness (cofib∙ (fst f)) 9 8 (1 , refl)
    → (m : ℕ) → pos m ℤ[ ℤGroup/ 2 ]· fone ≡ fone
    → ¬ (pos (m · 2) ℤ[ G ]· ST.∣ f ∣₂ ≡ 1π' 16)
  stable f sq m odd killed = PT.rec isProp⊥ (λ r →
    PT.rec isProp⊥ (λ s → DoubleReadout.At.On.nonzero r s f sq m odd killed)
      (Second.At.exists r)) First.exists

module FromSquare (h : S₊∙ 15 →∙ S₊∙ 8) (sq : W.Witness (cofib∙ (fst h)) 8 8 ≤-refl) where
  private
    module S = Iter.SphereMap 14 7 (fst h)
    module D = S.Square 8 8 ≤-refl sq
    top : W.Witness (cofib∙ (fst (S.pointed 0))) 9 8 (1 , refl)
    top = subst (W.Witness (cofib∙ (fst (S.pointed 0))) 9 8)
      (isProp≤ (D.bound 1) (1 , refl)) (D.persists 1)

  abstract
    nonzero : (m : ℕ) → pos m ℤ[ ℤGroup/ 2 ]· fone ≡ fone
      → ¬ (pos (m · 2) ℤ[ G ]· ST.∣ suspMap 14 h ∣₂ ≡ 1π' 16)
    nonzero m odd killed = stable (S.pointed 0) top m odd
      (cong (λ f → pos (m · 2) ℤ[ G ]· ST.∣ f ∣₂) (literal-is-pointed 14 h) ∙ killed)

module On (h : S₊∙ 15 →∙ S₊∙ 8) (chart : PT.∥ fiber (fst h) north ≃ S₊ 7 ∥₁) where
  private module P = FromSquare h (Sq.On.witness h chart)

  abstract
    two-nonzero : ¬ (pos 2 ℤ[ G ]· ST.∣ suspMap 14 h ∣₂ ≡ 1π' 16)
    two-nonzero = P.nonzero 1 refl

    thirty-nonzero : ¬ (pos 30 ℤ[ G ]· ST.∣ suspMap 14 h ∣₂ ≡ 1π' 16)
    thirty-nonzero = P.nonzero 15 refl
