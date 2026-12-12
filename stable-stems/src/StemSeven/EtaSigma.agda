{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.EtaSigma where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import StemSeven.HighObservationExpressions as W
import StemSeven.ExtraRelations as Extra

private
  module EtaColumn where
    -- The only degree-29 summand surviving pullback to the cone of η
    -- is Sq² on the degree-27 observation.
    open import StemSeven.SqTwo using (η)
    open import Cubical.Data.Nat.Order using (<→≢)
    open import Cubical.Data.Fin.Base using (fzero; fsuc)
    open import Cubical.Data.List.Base using ([]; _∷_)
    open import Cubical.Algebra.AbGroup.Base
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; 0ₕ∙)
    open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
    import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Support
    import HopfInvariantOne.Geometry.PositiveWordOnZero as Zero

    module C = Cof.PointedArrow η
    private
      module V = Support.At 27 26 η
      module H = AbGroupStr (coHomRedGr 29 ℤ/2 C.Cofiber .snd)
      squares = CohomologySquares C.Cofiber
      add-zero : {x y : coHomRedGr 29 ℤ/2 C.Cofiber .fst}
        → x ≡ H.0g → y ≡ H.0g → x H.+ y ≡ H.0g
      add-zero p q = cong₂ H._+_ p q ∙ H.+IdR H.0g

    column : (g : W.E.Generators squares)
      → W.E.evaluate squares g Extra.r10 ≡ SqRed⁺ 27 2 (g W.i₈)
    column g = cong (H._+_ _) (add-zero z0 (add-zero z1 (add-zero z2 refl))) ∙ H.+IdR _
      where
      z0 : SqRed⁺ 25 4 (SqRed⁺ 23 2 (g (fsuc (fsuc fzero)))) ≡ H.0g
      z0 = Zero.At.on-zero C.Cofiber 23 (4 ∷ 2 ∷ []) (g (fsuc (fsuc fzero)))
        (V.vanishes 21 (<→≢ (5 , refl)) (<→≢ (3 , refl)) _)
      z1 : SqRed⁺ 22 7 (SqRed⁺ 20 2 (g fzero)) ≡ H.0g
      z1 = Zero.At.on-zero C.Cofiber 20 (7 ∷ 2 ∷ []) (g fzero)
        (V.vanishes 18 (<→≢ (8 , refl)) (<→≢ (6 , refl)) _)
      z2 : SqRed⁺ 21 8 (g (fsuc fzero)) ≡ H.0g
      z2 = Zero.At.on-zero C.Cofiber 21 (8 ∷ []) (g (fsuc fzero))
        (V.vanishes 19 (<→≢ (7 , refl)) (<→≢ (5 , refl)) _)

-- The exceptional R₁₀ coordinate has a spherical test. First lift the
-- suspended octonionic map, then compose with the suspended complex Hopf
-- map. The two nonzero bottom restrictions give Sq⁸ and Sq² in turn.
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Nat.Order using (<→≢; isProp≤)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Detect
import HopfInvariantOne.Geometry.SuspendedSqWitness as Witness
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
import HopfInvariantOne.Geometry.SteenrodLayerRealization as Real
import HopfInvariantOne.Geometry.FiniteEMPointedSphereLifts as Lifts
import StemSeven.HighFirstStage as First
import StemSeven.HighSecondStage as Second
import StemSeven.HighTowerDetection as Read

import StemSeven.SqTwo as Eta
import StemSeven.SqEight as Sigma
open import StemSeven.Projection using (Projection; SphereFibre)
open Eta using (η)

private
  module I₀ = First.I
  first-off : (j : Fin 4) → ¬ (First.degree j ≡ 28)
  first-off (0 , _) = <→≢ (7 , refl)
  first-off (1 , _) = <→≢ (6 , refl)
  first-off (2 , _) = <→≢ (4 , refl)
  first-off (suc (suc (suc _)) , _) = <→≢ (0 , refl)

module _ (h : Projection) (q : SphereFibre h) (r : First.Stage.R.RealizationData) where
  private
    module S = Sigma.On h q
    module F = First.Stage.R.Chosen r
    f : S₊∙ 27 →∙ S₊∙ 20
    f = S.S.pointed 11
    top : Witness.Witness (cofib∙ (fst f)) 20 8 (12 , refl)
    top = subst (Witness.Witness (cofib∙ (fst f)) 20 8)
      (isProp≤ (S.bound 12) (12 , refl)) (S.suspended 12)

  module _ (x : coHomRed 28 ℤ/2 F.S.next)
    (eq : LES.Sequence.connecting F.S.projection ℤ/2 28 .fst x
      ≡ W.E.evaluate (Real.CohomologySquares F.C.Cofiber) F.layer-generator Extra.r10) where
    private
      module Test (y : S₊∙ 27 →∙ I₀.S.next)
        (nz : ¬ (coHomFun∙ 27 y ST.∣ r .fst W.i₈ ∣₂ ≡ 0ₕ∙ 27))
        (z : S₊∙ 28 →∙ F.S.next) (square : F.S.projection ∘∙ z ≡ y ∘∙ η) where
        module C = Cof.PointedArrow η
        module M = Square.At η F.S.projection z y (λ b → cong (λ g → fst g b) (sym square))
        module E = LES.Sequence η ℤ/2 28
        module D = Detect.At 25 27 2 (1 , refl) (25 , refl) η
        a = F.layer-generator W.i₈
        v : coHomRed 27 ℤ/2 C.Cofiber
        v = coHomFun∙ 27 M.map a
        bottom : coHomFun∙ 27 C.quotient v ≡ coHomFun∙ 27 y ST.∣ r .fst W.i₈ ∣₂
        bottom = Exact.Functor.compose ℤ/2 27 C.quotient M.map a
          ∙ Exact.Functor.homotopy ℤ/2 27 (M.map ∘∙ C.quotient) (F.C.quotient ∘∙ y) (λ _ → refl) a
          ∙ sym (Exact.Functor.compose ℤ/2 27 y F.C.quotient a)
          ∙ cong (coHomFun∙ 27 y) (F.generator-restriction W.i₈)
        relation : coHomFun∙ 29 M.map (LES.Sequence.connecting F.S.projection ℤ/2 28 .fst x)
          ≡ Sq.SqRed⁺ 27 2 v
        relation = cong (coHomFun∙ 29 M.map) eq
          ∙ W.E.map-evaluation (Real.pullback M.map) F.layer-generator Extra.r10
          ∙ EtaColumn.column (λ j → coHomFun∙ (First.degree j) M.map (F.layer-generator j))
        nonzero : ¬ (coHomFun∙ 28 z x ≡ 0ₕ∙ 28)
        nonzero null = D.detects Eta.witness v (λ e → nz (sym bottom ∙ e))
          (sym relation ∙ M.In.connecting-square ℤ/2 28 x
            ∙ cong (fst E.connecting) null ∙ IsGroupHom.pres1 (snd E.connecting))

    abstract
      detects : PT.∥ Σ[ z ∈ (S₊∙ 28 →∙ F.S.next) ] ¬ (coHomFun∙ 28 z x ≡ 0ₕ∙ 28) ∥₁
      detects = PT.rec PT.squash₁ (λ s → PT.rec PT.squash₁
        (λ { (y , p) → PT.map (λ { (z , e) → z ,
          Test.nonzero y (Read.At.Initial.detects r s f top y p) z e })
          (Lifts.At.off F.observations 26 (y ∘∙ η) first-off) })
        (Lifts.At.off I₀.observations 25 f (λ _ → <→≢ (6 , refl)))) (Second.At.exists r)
