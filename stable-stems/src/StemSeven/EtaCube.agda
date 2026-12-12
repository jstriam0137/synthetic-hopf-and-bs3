{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.EtaCube where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import StemThree.LowObservationExpressions as W

private
  module SquareColumns where
    open import Cubical.Data.Nat.Order using (<→≢)
    open import Cubical.Data.Fin.Base using (fzero; fsuc)
    open import Cubical.Data.List.Base using ([]; _∷_)
    open import Cubical.Algebra.AbGroup.Base
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; 0ₕ∙)
    open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
    import HopfInvariantOne.Geometry.CofiberCounit as Cof
    import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Support
    import HopfInvariantOne.Geometry.PositiveWordOnZero as Zero

    -- The r4 and third syzygy give the successive Sq² operations on η-cones.
    module A (f : S₊∙ 22 →∙ S₊∙ 21) where
      module C = Cof.PointedArrow f
      module V = Support.At 21 20 f
      module H = AbGroupStr (coHomRedGr 23 ℤ/2 C.Cofiber .snd)
      squares = CohomologySquares C.Cofiber

      abstract
        read : (g : W.E.Generators squares)
          → W.E.evaluate squares g W.r4 ≡ SqRed⁺ 21 2 (g (fsuc fzero))
        read g = cong (H._+_ _) (cong (H._+ H.0g) z ∙ H.+IdR _) ∙ H.+IdR _
          where
          z : SqRed⁺ 20 3 (g fzero) ≡ H.0g
          z = Zero.At.on-zero C.Cofiber 20 (3 ∷ []) (g fzero)
            (V.vanishes 18 (<→≢ (2 , refl)) (<→≢ (0 , refl)) _)

    module B (f : S₊∙ 23 →∙ S₊∙ 22) where
      module C = Cof.PointedArrow f
      module V = Support.At 22 21 f
      module H = AbGroupStr (coHomRedGr 24 ℤ/2 C.Cofiber .snd)
      squares = CohomologySquares C.Cofiber

      abstract
        read : (g : W.T.Generators squares)
          → W.T.evaluate squares g W.third ≡ SqRed⁺ 22 2 (g (fsuc fzero))
        read g = cong₂ H._+_ z (cong (H._+_ _) (cong (H._+ H.0g) q ∙ H.+IdR _) ∙ H.+IdR _) ∙ H.+IdL _
          where
          z : SqRed⁺ 23 1 (g (fsuc (fsuc fzero))) ≡ H.0g
          z = Zero.At.on-zero C.Cofiber 23 (1 ∷ []) (g (fsuc (fsuc fzero)))
            (V.vanishes 21 (<→≢ (0 , refl)) (λ p → <→≢ (0 , refl) (sym p)) _)
          q : SqRed⁺ 20 4 (g fzero) ≡ H.0g
          q = Zero.At.on-zero C.Cofiber 20 (4 ∷ []) (g fzero)
            (V.vanishes 18 (<→≢ (3 , refl)) (<→≢ (1 , refl)) _)

private
  module EtaRead where
    open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
    open import Cubical.Data.Nat.Order using (≤-refl)
    open import Cubical.Data.Fin.Base using (fzero; fsuc)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Pushout.Base using (cofib∙)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
    import Cubical.HITs.SetTruncation as ST
    import HopfInvariantOne.Geometry.CofiberCounit as Cof
    import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
    import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
    import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
    import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Detect
    import HopfInvariantOne.Geometry.SuspendedSqWitness as Witness
    import HopfInvariantOne.Geometry.SphericalInitialLifts as Spherical
    import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
    import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
    import HopfInvariantOne.Geometry.SteenrodLayerRealization as Real
    import StemThree.LowFirstStage as First
    import StemThree.LowSecondStage as Second
    import StemThree.LowThirdStage as Third

    module At (r : First.Stage.R.RealizationData) (s : Second.At.Stage.R.RealizationData r) where
      module I = First.I using (module S; module C)
      module F = First.Stage.R.Chosen r using (module S; module C; generator-restriction; layer-generator)
      module S = Second.At r using (module Stage; degree)
      module G = S.Stage.R.Chosen s using (module S; module C; generator-restriction; layer-generator)
      module T = Third.At r s using (Span24; module Realize)
      e2 : coHomRed 21 ℤ/2 I.S.next
      e2 = ST.∣ r .fst (fsuc fzero) ∣₂

      module Initial (f : S₊∙ 21 →∙ S₊∙ 20)
        (witness : Witness.Witness (cofib∙ (f .fst)) 20 2 (18 , refl))
        (y : S₊∙ 21 →∙ I.S.next) (square : I.S.projection ∘∙ y ≡ f) where
        private
          module C = Cof.PointedArrow f using (Cofiber; quotient)
          module M = Square.At f I.S.projection y (idfun∙ (S₊∙ 20))
            (λ x → cong (λ z → z .fst x) (sym square)) using (map; module In)
          module E = LES.Sequence f ℤ/2 21 using (connecting)
          module D = Detect.At 18 20 2 (1 , refl) (18 , refl) f using (detects)
          v : coHomRed 20 ℤ/2 C.Cofiber
          v = coHomFun∙ 20 M.map First.u
          restriction : coHomFun∙ 20 I.C.quotient First.u ≡ Sphere.Top.generator 20
          restriction = cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 20) refl)
          bottom : coHomFun∙ 20 C.quotient v ≡ Sphere.Top.generator 20
          bottom = Exact.Functor.compose ℤ/2 20 C.quotient M.map First.u
            ∙ Exact.Functor.homotopy ℤ/2 20 (M.map ∘∙ C.quotient) I.C.quotient (λ _ → refl) First.u
            ∙ restriction
          nonzero : ¬ (Sq.SqRed⁺ 20 2 v ≡ 0ₕ∙ 22)
          nonzero = D.detects witness v (λ z → Sphere.Top.nonzero 20 (sym bottom ∙ z))
        detects : ¬ (coHomFun∙ 21 y e2 ≡ 0ₕ∙ 21)
        detects null = nonzero (sym (Sq.SqRed⁺-natural 20 2 M.map First.u)
          ∙ cong (coHomFun∙ 22 M.map) (sym (r .snd (fsuc fzero)))
          ∙ M.In.connecting-square ℤ/2 21 e2
          ∙ cong (E.connecting .fst) null ∙ IsGroupHom.pres1 (E.connecting .snd))

      module Middle (f : S₊∙ 22 →∙ S₊∙ 21) (wit : Witness.Witness
        (cofib∙ (fst f)) 21 2 (19 , refl)) (y : S₊∙ 21 →∙ I.S.next)
        (nz : ¬ (coHomFun∙ 21 y ST.∣ r .fst (fsuc fzero) ∣₂ ≡ 0ₕ∙ 21))
        (z : S₊∙ 22 →∙ F.S.next) (square : F.S.projection ∘∙ z ≡ y ∘∙ f) where
        x : coHomRed 22 ℤ/2 F.S.next
        x = ST.∣ s .fst (fsuc fzero) ∣₂
        module C = Cof.PointedArrow f using (Cofiber; quotient)
        module M = Square.At f F.S.projection z y (λ b → cong (λ g → fst g b) (sym square)) using (map; module In)
        module E = LES.Sequence f ℤ/2 22 using (connecting)
        module D = Detect.At 19 21 2 (1 , refl) (19 , refl) f using (detects)
        a = F.layer-generator (fsuc fzero)
        v : coHomRed 21 ℤ/2 C.Cofiber
        v = coHomFun∙ 21 M.map a
        bottom : coHomFun∙ 21 C.quotient v ≡ coHomFun∙ 21 y ST.∣ r .fst (fsuc fzero) ∣₂
        bottom = Exact.Functor.compose ℤ/2 21 C.quotient M.map a
          ∙ Exact.Functor.homotopy ℤ/2 21 (M.map ∘∙ C.quotient) (F.C.quotient ∘∙ y) (λ _ → refl) a
          ∙ sym (Exact.Functor.compose ℤ/2 21 y F.C.quotient a)
          ∙ cong (coHomFun∙ 21 y) (F.generator-restriction (fsuc fzero))
        relation : coHomFun∙ 23 M.map (LES.Sequence.connecting F.S.projection ℤ/2 22 .fst x)
          ≡ Sq.SqRed⁺ 21 2 v
        relation = cong (coHomFun∙ 23 M.map) (s .snd (fsuc fzero))
          ∙ W.E.map-evaluation (Real.pullback M.map) F.layer-generator W.r4
          ∙ SquareColumns.A.read f (λ j → coHomFun∙ (First.degree j) M.map (F.layer-generator j))
        nonzero : ¬ (coHomFun∙ 22 z x ≡ 0ₕ∙ 22)
        nonzero null = D.detects wit v (λ e → nz (sym bottom ∙ e))
          (sym relation ∙ M.In.connecting-square ℤ/2 22 x
            ∙ cong (fst E.connecting) null ∙ IsGroupHom.pres1 (snd E.connecting))

      module Last (f : S₊∙ 23 →∙ S₊∙ 22) (wit : Witness.Witness (cofib∙ (fst f)) 22 2 (20 , refl))
        (span : T.Span24) (t : T.Realize.Last.RealizationData span) (y : S₊∙ 22 →∙ F.S.next)
        (nz : ¬ (coHomFun∙ 22 y ST.∣ s .fst (fsuc fzero) ∣₂ ≡ 0ₕ∙ 22))
        (z : S₊∙ 23 →∙ G.S.next) (square : G.S.projection ∘∙ z ≡ y ∘∙ f) where
        x : coHomRed 23 ℤ/2 G.S.next
        x = ST.∣ t .fst fzero ∣₂
        module C = Cof.PointedArrow f using (Cofiber; quotient)
        module M = Square.At f G.S.projection z y (λ b → cong (λ g → fst g b) (sym square)) using (map; module In)
        module E = LES.Sequence f ℤ/2 23 using (connecting)
        module D = Detect.At 20 22 2 (1 , refl) (20 , refl) f using (detects)
        a = G.layer-generator (fsuc fzero)
        v : coHomRed 22 ℤ/2 C.Cofiber
        v = coHomFun∙ 22 M.map a
        bottom : coHomFun∙ 22 C.quotient v ≡ coHomFun∙ 22 y ST.∣ s .fst (fsuc fzero) ∣₂
        bottom = Exact.Functor.compose ℤ/2 22 C.quotient M.map a
          ∙ Exact.Functor.homotopy ℤ/2 22 (M.map ∘∙ C.quotient) (G.C.quotient ∘∙ y) (λ _ → refl) a
          ∙ sym (Exact.Functor.compose ℤ/2 22 y G.C.quotient a)
          ∙ cong (coHomFun∙ 22 y) (G.generator-restriction (fsuc fzero))
        relation : coHomFun∙ 24 M.map (LES.Sequence.connecting G.S.projection ℤ/2 23 .fst x)
          ≡ Sq.SqRed⁺ 22 2 v
        relation = cong (coHomFun∙ 24 M.map) (t .snd fzero)
          ∙ W.T.map-evaluation (Real.pullback M.map) G.layer-generator W.third
          ∙ SquareColumns.B.read f (λ j → coHomFun∙ (S.degree j) M.map (G.layer-generator j))
        nonzero : ¬ (coHomFun∙ 23 z x ≡ 0ₕ∙ 23)
        nonzero null = D.detects wit v (λ e → nz (sym bottom ∙ e))
          (sym relation ∙ M.In.connecting-square ℤ/2 23 x
            ∙ cong (fst E.connecting) null ∙ IsGroupHom.pres1 (snd E.connecting))

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc; fone)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Algebra.AbGroup.Base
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

open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
import HopfInvariantOne.Geometry.SphereInitialEMStage as EM

import StemThree.OffDegreeProjection as Injective
import StemThree.TwoPrimaryReadout as Algebra
import StemThree.SphericalModTwoReadout as Coefficient

module At (f : S₊∙ 21 →∙ S₊∙ 20) (g : S₊∙ 22 →∙ S₊∙ 21) (h : S₊∙ 23 →∙ S₊∙ 22)
  (sq20 : Witness.Witness (cofib∙ (fst f)) 20 2 (18 , refl))
  (sq21 : Witness.Witness (cofib∙ (fst g)) 21 2 (19 , refl))
  (sq22 : Witness.Witness (cofib∙ (fst h)) 22 2 (20 , refl))
  (r : First.Stage.R.RealizationData) (s : Second.At.Stage.R.RealizationData r)
  (span : Third.At.Span24 r s) where
  cube = f ∘∙ (g ∘∙ h)
  module I = First.I using (observations; module S)
  module F = First.Stage.R.Chosen r using (observations; module S)
  module S = Second.At r using (degree; module Stage)
  module G = S.Stage.R.Chosen s using (observations; module S)
  module T = Third.At r s using (module Realize)
  module Last = T.Realize span using (exists; module Last)
  module D = EtaRead.At r s using (module Initial; module Middle; module Last)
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

    different : (j : Fin 3) → ¬ (First.degree j ≡ 22)
    different (0 , _) = <→≢ (1 , refl)
    different (1 , _) = <→≢ (0 , refl)
    different (suc (suc _) , _) p = <→≢ (0 , refl) (sym p)

    -- The last coordinate can have degree 23. For that coordinate, first
    -- pull back to S²² and use the vanishing there before composing with η.
    module Get (v : S₊∙ 22 →∙ F.S.next) where
      module C = Lift.Coordinates G.observations (v ∘∙ h)
      zero : C.CoordinateZero
      zero j@(0 , _) = EM.Initial.other-degree 22 19 (<→≢ (2 , refl)) _
      zero j@(1 , _) = EM.Initial.other-degree 22 21 (<→≢ (0 , refl)) _
      zero j@(suc (suc _) , _) =
        cong ST.∣_∣₂ (sym (∘∙-assoc (G.observations j) v (h)))
        ∙ cong (coHomFun∙ 23 (h)) (EM.Initial.other-degree 21 22
           (λ p → <→≢ (0 , refl) (sym p)) ST.∣ G.observations j ∘∙ v ∣₂)
        ∙ IsGroupHom.pres1 (snd (coHomHom∙ {G = ℤ/2} 23 (h)))
      exists : PT.∥ C.LiftData ∥₁
      exists = C.merely-lift zero

    module Finish (t : Last.Last.RealizationData)
      (u : Lift.Coordinates.LiftData I.observations (f))
      (v : Lift.Coordinates.LiftData F.observations (u .fst ∘∙ g))
      (w : Lift.Coordinates.LiftData G.observations (v .fst ∘∙ h)) where
      module Step1 = D.Initial f sq20 (u .fst) (u .snd) using (detects)
      module Step2 = D.Middle g sq21 (u .fst) Step1.detects (v .fst) (v .snd) using (nonzero)
      module Step3 = D.Last h sq22 span t (v .fst) Step2.nonzero (w .fst) (w .snd) using (nonzero; x)
      abstract
        certificate : Σ[ e ∈ AbGroupHom (πAb 21 G.S.next) ℤ/2 ]
          e .fst (R.cl {X = G.S.next} (w .fst)) ≡ fone
        certificate = Coefficient.readout 21 {X = G.S.next} (w .fst) Step3.x Step3.nonzero

      a = u .fst ∘∙ (g ∘∙ h)
      b = v .fst ∘∙ h
      pa : I.S.projection ∘∙ a ≡ cube
      pa = sym (∘∙-assoc I.S.projection (u .fst) (g ∘∙ h)) ∙ cong (_∘∙ (g ∘∙ h)) (u .snd)
      pb : F.S.projection ∘∙ b ≡ a
      pb = sym (∘∙-assoc F.S.projection (v .fst) (h)) ∙ cong (_∘∙ h) (v .snd)
        ∙ ∘∙-assoc (u .fst) (g) (h)

      abstract
        finish : ¬ (ST.∣ cube ∣₂ ≡ 1π' 23)
        finish killed = snotz (cong fst (sym (snd certificate)
          ∙ cong (fst (fst certificate)) killed-w ∙ IsGroupHom.pres1 (snd (fst certificate))))
          where
          killed-a : R.cl {X = I.S.next} a ≡ A1.0g
          killed-a = P0.injective _ (R.natural {X = I.S.next} {Y = S₊∙ 20} I.S.projection a
            ∙ cong (R.cl {X = S₊∙ 20}) pa
            ∙ cong (Iso.fun (π'Gr≅πGr 22 (S₊∙ 20) .fst)) killed
            ∙ IsGroupHom.pres1 (π'Gr≅πGr 22 (S₊∙ 20) .snd))
          killed-b : R.cl {X = F.S.next} b ≡ A2.0g
          killed-b = P1.injective _ (R.natural {X = F.S.next} {Y = I.S.next} F.S.projection b
            ∙ cong (R.cl {X = I.S.next}) pb ∙ killed-a)
          killed-w : R.cl {X = G.S.next} (fst w) ≡ AbGroupStr.0g (snd (πAb 21 G.S.next))
          killed-w = P2.injective _ (R.natural {X = G.S.next} {Y = F.S.next} G.S.projection (fst w)
            ∙ cong (R.cl {X = F.S.next}) (snd w) ∙ killed-b)

  abstract
    nonzero : ¬ (ST.∣ cube ∣₂ ≡ 1π' 23)
    nonzero killed = PT.rec isProp⊥ (λ t →
      PT.rec isProp⊥ (λ u →
        PT.rec isProp⊥ (λ v →
          PT.rec isProp⊥ (λ w → Finish.finish t u v w killed)
            (Get.exists (fst v)))
          (Lifts.At.off F.observations 20 (fst u ∘∙ g) different))
        (Lifts.At.off I.observations 19 (f) (λ _ → <→≢ (0 , refl)))) Last.exists
