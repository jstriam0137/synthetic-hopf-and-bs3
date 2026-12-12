{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemThree.LowTowerDetection where

-- Actual cohomological readouts of the first lift and its two consecutive
-- doubled lifts. Realization data consists of maps produced by exactness.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Fin.Base using (fzero; fsuc)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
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
import StemThree.LowObservationExpressions as W
import StemThree.LowFirstStage as First
import StemThree.LowSecondStage as Second
import StemThree.LowThirdStage as Third
import StemThree.LowMooreColumns as Column
import StemThree.MooreSquareReadout as Moore

module At (r : First.Stage.R.RealizationData) (s : Second.At.Stage.R.RealizationData r) where
  module I = First.I
  module F = First.Stage.R.Chosen r
  module S = Second.At r
  module G = S.Stage.R.Chosen s
  module T = Third.At r s
  e4 : coHomRed 23 ℤ/2 I.S.next
  e4 = ST.∣ r .fst (fsuc (fsuc fzero)) ∣₂
  r5 : coHomRed 23 ℤ/2 F.S.next
  r5 = ST.∣ s .fst (fsuc (fsuc fzero)) ∣₂
  twice = Spherical.Initial.twice 21

  module Initial (f : S₊∙ 23 →∙ S₊∙ 20)
    (witness : Witness.Witness (cofib∙ (f .fst)) 20 4 (16 , refl))
    (y : S₊∙ 23 →∙ I.S.next) (square : I.S.projection ∘∙ y ≡ f) where
    private
      module C = Cof.PointedArrow f
      module M = Square.At f I.S.projection y (idfun∙ (S₊∙ 20))
        (λ x → cong (λ z → z .fst x) (sym square))
      module E = LES.Sequence f ℤ/2 23
      module D = Detect.At 18 22 4 (3 , refl) (16 , refl) f
      v : coHomRed 20 ℤ/2 C.Cofiber
      v = coHomFun∙ 20 M.map First.u
      restriction : coHomFun∙ 20 I.C.quotient First.u ≡ Sphere.Top.generator 20
      restriction = cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 20) refl)
      bottom : coHomFun∙ 20 C.quotient v ≡ Sphere.Top.generator 20
      bottom = Exact.Functor.compose ℤ/2 20 C.quotient M.map First.u
        ∙ Exact.Functor.homotopy ℤ/2 20 (M.map ∘∙ C.quotient) I.C.quotient (λ _ → refl) First.u
        ∙ restriction
      nonzero : ¬ (Sq.SqRed⁺ 20 4 v ≡ 0ₕ∙ 24)
      nonzero = D.detects witness v (λ z → Sphere.Top.nonzero 20 (sym bottom ∙ z))
    detects : ¬ (coHomFun∙ 23 y e4 ≡ 0ₕ∙ 23)
    detects null = nonzero (sym (Sq.SqRed⁺-natural 20 4 M.map First.u)
      ∙ cong (coHomFun∙ 24 M.map) (sym (r .snd (fsuc (fsuc fzero))))
      ∙ M.In.connecting-square ℤ/2 23 e4
      ∙ cong (E.connecting .fst) null ∙ IsGroupHom.pres1 (E.connecting .snd))

  module Double (y : S₊∙ 23 →∙ I.S.next) (z : S₊∙ 23 →∙ F.S.next)
    (square : F.S.projection ∘∙ z ≡ y ∘∙ twice) where
    private
      module M = Moore.At 21 F.S.projection y z square
      a = F.layer-generator (fsuc (fsuc fzero))
      relation : coHomFun∙ 24 M.S.map (M.connecting r5)
        ≡ Sq.SqRed⁺ 23 1 (coHomFun∙ 23 M.S.map a)
      relation = cong (coHomFun∙ 24 M.S.map) (Moore.same-degree (M.E.connecting .fst r5) M.output-path)
        ∙ cong (coHomFun∙ 24 M.S.map) (s .snd (fsuc (fsuc fzero)))
        ∙ W.E.map-evaluation (Real.pullback M.S.map) F.layer-generator W.r5
        ∙ Column.first (λ j → coHomFun∙ (First.degree j) M.S.map (F.layer-generator j))
    detects : ¬ (coHomFun∙ 23 y e4 ≡ 0ₕ∙ 23)
      → ¬ (coHomFun∙ 23 z r5 ≡ 0ₕ∙ 23)
    detects nz = M.detects-pulled a r5 relation
      (λ p → nz (sym (cong (coHomFun∙ 23 y) (F.generator-restriction (fsuc (fsuc fzero)))) ∙ p))

  module DoubleAgain (span : T.Span24) (t : T.Realize.Last.RealizationData span)
    (y : S₊∙ 23 →∙ F.S.next) (z : S₊∙ 23 →∙ G.S.next)
    (square : G.S.projection ∘∙ z ≡ y ∘∙ twice) where
    c : coHomRed 23 ℤ/2 G.S.next
    c = ST.∣ t .fst fzero ∣₂
    private
      module M = Moore.At 21 G.S.projection y z square
      a = G.layer-generator (fsuc (fsuc fzero))
      relation : coHomFun∙ 24 M.S.map (M.connecting c)
        ≡ Sq.SqRed⁺ 23 1 (coHomFun∙ 23 M.S.map a)
      relation = cong (coHomFun∙ 24 M.S.map) (Moore.same-degree (M.E.connecting .fst c) M.output-path)
        ∙ cong (coHomFun∙ 24 M.S.map) (t .snd fzero)
        ∙ W.T.map-evaluation (Real.pullback M.S.map) G.layer-generator W.third
        ∙ Column.second (λ j → coHomFun∙ (S.degree j) M.S.map (G.layer-generator j))
    detects : ¬ (coHomFun∙ 23 y r5 ≡ 0ₕ∙ 23)
      → ¬ (coHomFun∙ 23 z c ≡ 0ₕ∙ 23)
    detects nz = M.detects-pulled a c relation
      (λ p → nz (sym (cong (coHomFun∙ 23 y) (G.generator-restriction (fsuc (fsuc fzero)))) ∙ p))
