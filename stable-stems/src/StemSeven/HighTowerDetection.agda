{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.HighTowerDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Fin.Base using (fzero; fsuc)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SphericalInitialLifts as Spherical
import StemSeven.HighObservationExpressions as W

private
  module HighMooreColumns where
    -- Adapted from StemThree.LowMooreColumns for the seventh stem.

    -- On the actual degree-two cone in dimension 27, every lower-degree
    -- summand disappears. Both displayed tower differentials reduce to Sq¹
    -- of their top coordinate. This is a geometric two-cell computation.
    open import Cubical.Data.Nat.Order using (<→≢)
    open import Cubical.Data.List.Base using ([]; _∷_)
    open import Cubical.Algebra.AbGroup.Base
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; 0ₕ∙)
    open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
    import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Support
    import HopfInvariantOne.Geometry.PositiveWordOnZero as Zero

    module C = Cof.PointedArrow (Spherical.Initial.twice 25)
    private
      module V = Support.At 26 26 (Spherical.Initial.twice 25)
      module H = AbGroupStr (coHomRedGr 28 ℤ/2 C.Cofiber .snd)
      squares = CohomologySquares C.Cofiber
      add-zero : {x y : coHomRedGr 28 ℤ/2 C.Cofiber .fst}
        → x ≡ H.0g → y ≡ H.0g → x H.+ y ≡ H.0g
      add-zero p q = cong₂ H._+_ p q ∙ H.+IdR H.0g

    first : (g : W.E.Generators squares)
      → W.E.evaluate squares g W.r9 ≡ SqRed⁺ 27 1 (g W.i₈)
    first g = cong (H._+_ _) (add-zero z0 (add-zero z1 (add-zero z2 refl))) ∙ H.+IdR _
      where
      z0 : SqRed⁺ 24 4 (SqRed⁺ 23 1 (g (fsuc (fsuc fzero)))) ≡ H.0g
      z0 = Zero.At.on-zero C.Cofiber 23 (4 ∷ 1 ∷ []) (g (fsuc (fsuc fzero)))
        (V.vanishes 21 (<→≢ (4 , refl)) (<→≢ (3 , refl)) _)
      z1 : SqRed⁺ 20 8 (g fzero) ≡ H.0g
      z1 = Zero.At.on-zero C.Cofiber 20 (8 ∷ []) (g fzero)
        (V.vanishes 18 (<→≢ (7 , refl)) (<→≢ (6 , refl)) _)
      z2 : SqRed⁺ 21 7 (g (fsuc fzero)) ≡ H.0g
      z2 = Zero.At.on-zero C.Cofiber 21 (7 ∷ []) (g (fsuc fzero))
        (V.vanishes 19 (<→≢ (6 , refl)) (<→≢ (5 , refl)) _)

    second : (g : W.T.Generators squares)
      → W.T.evaluate squares g W.third ≡ SqRed⁺ 27 1 (g W.i₈)
    second g = cong (H._+_ _) (add-zero z0 (add-zero z1 (add-zero z2 (add-zero z3 refl)))) ∙ H.+IdR _
      where
      z0 : SqRed⁺ 23 5 (g (fsuc (fsuc fzero))) ≡ H.0g
      z0 = Zero.At.on-zero C.Cofiber 23 (5 ∷ []) (g (fsuc (fsuc fzero)))
        (V.vanishes 21 (<→≢ (4 , refl)) (<→≢ (3 , refl)) _)
      z1 : SqRed⁺ 24 4 (SqRed⁺ 22 2 (g (fsuc fzero))) ≡ H.0g
      z1 = Zero.At.on-zero C.Cofiber 22 (4 ∷ 2 ∷ []) (g (fsuc fzero))
        (V.vanishes 20 (<→≢ (5 , refl)) (<→≢ (4 , refl)) _)
      z2 : SqRed⁺ 20 8 (g fzero) ≡ H.0g
      z2 = Zero.At.on-zero C.Cofiber 20 (8 ∷ []) (g fzero)
        (V.vanishes 18 (<→≢ (7 , refl)) (<→≢ (6 , refl)) _)
      z3 : SqRed⁺ 22 6 (SqRed⁺ 20 2 (g fzero)) ≡ H.0g
      z3 = Zero.At.on-zero C.Cofiber 20 (6 ∷ 2 ∷ []) (g fzero)
        (V.vanishes 18 (<→≢ (7 , refl)) (<→≢ (6 , refl)) _)

-- Adapted from StemThree.LowTowerDetection for the seventh stem.

-- Actual cohomological readouts of the first lift and its two consecutive
-- doubled lifts. Realization data consists of maps produced by exactness.
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Detect
import HopfInvariantOne.Geometry.SuspendedSqWitness as Witness
import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
import HopfInvariantOne.Geometry.SteenrodLayerRealization as Real
import StemSeven.HighFirstStage as First
import StemSeven.HighSecondStage as Second
import StemSeven.HighThirdStage as Third

import StemThree.MooreSquareReadout as Moore

module At (r : First.Stage.R.RealizationData) (s : Second.At.Stage.R.RealizationData r) where
  module I = First.I
  module F = First.Stage.R.Chosen r
  module S = Second.At r
  module G = S.Stage.R.Chosen s
  module T = Third.At r s
  e8 : coHomRed 27 ℤ/2 I.S.next
  e8 = ST.∣ r .fst W.i₈ ∣₂
  r9 : coHomRed 27 ℤ/2 F.S.next
  r9 = ST.∣ s .fst W.i₈ ∣₂
  twice = Spherical.Initial.twice 25

  module Initial (f : S₊∙ 27 →∙ S₊∙ 20)
    (witness : Witness.Witness (cofib∙ (f .fst)) 20 8 (12 , refl))
    (y : S₊∙ 27 →∙ I.S.next) (square : I.S.projection ∘∙ y ≡ f) where
    private
      module C = Cof.PointedArrow f
      module M = Square.At f I.S.projection y (idfun∙ (S₊∙ 20))
        (λ x → cong (λ z → z .fst x) (sym square))
      module E = LES.Sequence f ℤ/2 27
      module D = Detect.At 18 26 8 (7 , refl) (12 , refl) f
      v : coHomRed 20 ℤ/2 C.Cofiber
      v = coHomFun∙ 20 M.map First.u
      restriction : coHomFun∙ 20 I.C.quotient First.u ≡ Sphere.Top.generator 20
      restriction = cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 20) refl)
      bottom : coHomFun∙ 20 C.quotient v ≡ Sphere.Top.generator 20
      bottom = Exact.Functor.compose ℤ/2 20 C.quotient M.map First.u
        ∙ Exact.Functor.homotopy ℤ/2 20 (M.map ∘∙ C.quotient) I.C.quotient (λ _ → refl) First.u
        ∙ restriction
      nonzero : ¬ (Sq.SqRed⁺ 20 8 v ≡ 0ₕ∙ 28)
      nonzero = D.detects witness v (λ z → Sphere.Top.nonzero 20 (sym bottom ∙ z))
    detects : ¬ (coHomFun∙ 27 y e8 ≡ 0ₕ∙ 27)
    detects null = nonzero (sym (Sq.SqRed⁺-natural 20 8 M.map First.u)
      ∙ cong (coHomFun∙ 28 M.map) (sym (r .snd W.i₈))
      ∙ M.In.connecting-square ℤ/2 27 e8
      ∙ cong (E.connecting .fst) null ∙ IsGroupHom.pres1 (E.connecting .snd))

  module Double (y : S₊∙ 27 →∙ I.S.next) (z : S₊∙ 27 →∙ F.S.next)
    (square : F.S.projection ∘∙ z ≡ y ∘∙ twice) where
    private
      module M = Moore.At 25 F.S.projection y z square
      a = F.layer-generator W.i₈
      relation : coHomFun∙ 28 M.S.map (M.connecting r9)
        ≡ Sq.SqRed⁺ 27 1 (coHomFun∙ 27 M.S.map a)
      relation = cong (coHomFun∙ 28 M.S.map) (Moore.same-degree (M.E.connecting .fst r9) M.output-path)
        ∙ cong (coHomFun∙ 28 M.S.map) (s .snd W.i₈)
        ∙ W.E.map-evaluation (Real.pullback M.S.map) F.layer-generator W.r9
        ∙ HighMooreColumns.first (λ j → coHomFun∙ (First.degree j) M.S.map (F.layer-generator j))
    detects : ¬ (coHomFun∙ 27 y e8 ≡ 0ₕ∙ 27)
      → ¬ (coHomFun∙ 27 z r9 ≡ 0ₕ∙ 27)
    detects nz = M.detects-pulled a r9 relation
      (λ p → nz (sym (cong (coHomFun∙ 27 y) (F.generator-restriction W.i₈)) ∙ p))

  module DoubleAgain (span : T.Span28) (t : T.Realize.Last.RealizationData span)
    (y : S₊∙ 27 →∙ F.S.next) (z : S₊∙ 27 →∙ G.S.next)
    (square : G.S.projection ∘∙ z ≡ y ∘∙ twice) where
    c : coHomRed 27 ℤ/2 G.S.next
    c = ST.∣ t .fst fzero ∣₂
    private
      module M = Moore.At 25 G.S.projection y z square
      a = G.layer-generator W.i₈
      relation : coHomFun∙ 28 M.S.map (M.connecting c)
        ≡ Sq.SqRed⁺ 27 1 (coHomFun∙ 27 M.S.map a)
      relation = cong (coHomFun∙ 28 M.S.map) (Moore.same-degree (M.E.connecting .fst c) M.output-path)
        ∙ cong (coHomFun∙ 28 M.S.map) (t .snd fzero)
        ∙ W.T.map-evaluation (Real.pullback M.S.map) G.layer-generator W.third
        ∙ HighMooreColumns.second (λ j → coHomFun∙ (S.degree j) M.S.map (G.layer-generator j))
    detects : ¬ (coHomFun∙ 27 y r9 ≡ 0ₕ∙ 27)
      → ¬ (coHomFun∙ 27 z c ≡ 0ₕ∙ 27)
    detects nz = M.detects-pulled a c relation
      (λ p → nz (sym (cong (coHomFun∙ 27 y) (G.generator-restriction W.i₈)) ∙ p))
