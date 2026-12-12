{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.Eight where

private
  module HighEight where
    -- Adapted from StemThree.LowTwelveNonzero for the seventh stem.

    -- The fixed low EM tower obstructs all periods indivisible by eight.
    -- Its only separate geometric ingredient is the degree-28 span theorem.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat using (suc; ℕ; isSetℕ)
    open import Cubical.Data.Nat.Mod using (_mod_)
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
    import StemSeven.HighFirstStage as First
    import StemSeven.HighSecondStage as Second
    import StemSeven.HighThirdStage as Third
    import StemSeven.HighObservationExpressions as W
    import StemSeven.HighTowerDetection as Detection
    import StemThree.OffDegreeProjection as Injective
    import StemSeven.DivideEight as Algebra
    import StemThree.SphericalModTwoReadout as Coefficient

    module At (r : First.Stage.R.RealizationData) (s : Second.At.Stage.R.RealizationData r)
      (span : Third.At.Span28 r s) where
      module I = First.I using (observations; module S)
      module F = First.Stage.R.Chosen r using (observations; module S)
      module S = Second.At r using (degree; module Stage)
      module G = S.Stage.R.Chosen s using (observations; module S)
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

      module On (f : S₊∙ 27 →∙ S₊∙ 20)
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
            abstract
              certificate : Σ[ e ∈ AbGroupHom (πAb 25 G.S.next) ℤ/2 ]
                e .fst (R.cl {X = G.S.next} (w .fst)) ≡ fone
              certificate = Coefficient.readout 25 {X = G.S.next} (w .fst) Step3.c nz
              evaluator : AbGroupHom (πAb 25 G.S.next) ℤ/2
              evaluator = certificate .fst
              value : evaluator .fst (R.cl {X = G.S.next} (w .fst)) ≡ fone
              value = certificate .snd
            pu : πAbMap 25 I.S.projection .fst (R.cl {X = I.S.next} (u .fst)) ≡ R.cl {X = S₊∙ 20} f
            pu = R.natural {X = I.S.next} {Y = S₊∙ 20} I.S.projection (u .fst) ∙ cong (R.cl {X = S₊∙ 20}) (u .snd)
            qv : πAbMap 25 F.S.projection .fst (R.cl {X = F.S.next}
              (v .fst)) ≡ pos 2 ℤ[ H1 ]· R.cl {X = I.S.next} (u .fst)
            qv = R.natural {X = F.S.next} {Y = I.S.next} F.S.projection (v .fst) ∙ cong (R.cl {X = I.S.next}) (v .snd)
              ∙ Lifts.At.double-class F.observations 25 (u .fst)
              ∙ sym (cong (A1._+_ (R.cl {X = I.S.next} (u .fst))) (A1.+IdR (R.cl {X = I.S.next} (u .fst))))
            rw : πAbMap 25 G.S.projection .fst (R.cl {X = G.S.next}
              (w .fst)) ≡ pos 2 ℤ[ H2 ]· R.cl {X = F.S.next} (v .fst)
            rw = R.natural {X = G.S.next} {Y = F.S.next} G.S.projection (w .fst) ∙ cong (R.cl {X = F.S.next}) (w .snd)
              ∙ Lifts.At.double-class G.observations 25 (v .fst)
              ∙ sym (cong (A2._+_ (R.cl {X = F.S.next} (v .fst))) (A2.+IdR (R.cl {X = F.S.next} (v .fst))))
            abstract
              finish : (n : ℕ) → (pos n ℤ[ H0 ]· R.cl {X = S₊∙ 20} f
                ≡ AbGroupStr.0g (πAb 25 (S₊∙ 20) .snd)) → n mod 8 ≡ 0
              finish = Algebra.At.divides H0 H1 H2 H3
                (πAbMap 25 I.S.projection) (πAbMap 25 F.S.projection) (πAbMap 25 G.S.projection)
                P0.injective P1.injective P2.injective
                (R.cl {X = S₊∙ 20} f) (R.cl {X = I.S.next} (u .fst))
                (R.cl {X = F.S.next} (v .fst)) (R.cl {X = G.S.next} (w .fst))
                pu qv rw evaluator value

        abstract
          loop-divides : (n : ℕ) → (pos n ℤ[ H0 ]· R.cl {X = S₊∙ 20} f
            ≡ AbGroupStr.0g (πAb 25 (S₊∙ 20) .snd)) → n mod 8 ≡ 0
          loop-divides n killed = PT.rec (isSetℕ _ _) (λ t →
            PT.rec (isSetℕ _ _) (λ u →
              PT.rec (isSetℕ _ _) (λ v →
                PT.rec (isSetℕ _ _) (λ w → Finish.finish t u v w n killed)
                  (Lifts.At.doubled G.observations 25 (v .fst)))
                (Lifts.At.doubled F.observations 25 (u .fst)))
              (Lifts.At.off I.observations 25 f (λ _ → <→≢ (6 , refl)))) Last.exists

          divides : (n : ℕ) → (pos n ℤ[ π'Gr 26 (S₊∙ 20) ]· ST.∣ f ∣₂ ≡ 1π' 27) → n mod 8 ≡ 0
          divides n killed = loop-divides n
            (sym (homPresℤ· (Iso.fun (π'Gr≅πGr 26 (S₊∙ 20) .fst) , π'Gr≅πGr 26 (S₊∙ 20) .snd) ST.∣ f ∣₂ (pos n))
              ∙ cong (Iso.fun (π'Gr≅πGr 26 (S₊∙ 20) .fst)) killed
              ∙ IsGroupHom.pres1 (π'Gr≅πGr 26 (S₊∙ 20) .snd))

private
  module EightFromSpan where
    -- The sole geometric hypothesis after constructing the second doubled
    -- lift is surjectivity of the first-layer restriction in degree 28.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Nat using (ℕ; isSetℕ)
    open import Cubical.Data.Nat.Mod using (_mod_)
    open import Cubical.Data.Nat.Order using (isProp≤; ≤-refl)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Empty using (isProp⊥)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.HITs.Pushout.Base using (cofib∙)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as PT
    import HopfInvariantOne.Geometry.SuspendedSqWitness as Witness
    import HopfInvariantOne.Geometry.IteratedTopSquare as Iter
    import StemSeven.HighFirstStage as First
    import StemSeven.HighSecondStage as Second
    import StemSeven.HighThirdStage as Third

    import StemSeven.HighSuspension as Susp
    import StemSeven.SqEight as Sq
    open import StemSeven.Projection using (Projection; SphereFibre; G)

    Span : Type₀
    Span = (r : First.Stage.R.RealizationData)
      (s : Second.At.Stage.R.RealizationData r) → Third.At.Span28 r s

    module Given (span : Span) where
      module FromSquare (h : Projection) (sq : Witness.Witness (cofib∙ (fst h)) 8 8 ≤-refl) where
        private
          module S = Iter.SphereMap 14 7 (fst h)
          module D = S.Square 8 8 ≤-refl sq
          f : S₊∙ 27 →∙ S₊∙ 20
          f = S.pointed 11
          top : Witness.Witness (cofib∙ (fst f)) 20 8 (12 , refl)
          top = subst (Witness.Witness (cofib∙ (fst f)) 20 8)
            (isProp≤ (D.bound 12) (12 , refl)) (D.persists 12)

        abstract
          at-twenty : (n : ℕ) → (pos n ℤ[ π'Gr 26 (S₊∙ 20) ]· ST.∣ f ∣₂ ≡ 1π' 27) → n mod 8 ≡ 0
          at-twenty n killed = PT.rec (isSetℕ _ _) (λ r →
            PT.rec (isSetℕ _ _) (λ s → HighEight.At.On.divides r s (span r s) f top n killed)
              (Second.At.exists r)) First.exists

          divides : (n : ℕ) → (pos n ℤ[ G ]· ST.∣ suspMap 14 h ∣₂ ≡ 1π' 16) → n mod 8 ≡ 0
          divides n killed = at-twenty n (Susp.On.annihilation-transfers h 11 (pos n) killed)

      abstract
        detect : (h : Projection) → SphereFibre h →
          (n : ℕ) → (pos n ℤ[ G ]· ST.∣ suspMap 14 h ∣₂ ≡ 1π' 16) → n mod 8 ≡ 0
        detect h q = FromSquare.divides h (Sq.On.witness h q)

-- Discharge the degree-28 span by the checked basis calculation.
open import StemSeven.Sixty using (span)

open EightFromSpan.Given span public using (detect; module FromSquare)
