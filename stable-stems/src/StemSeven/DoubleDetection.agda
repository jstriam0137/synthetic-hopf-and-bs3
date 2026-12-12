{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.DoubleDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Fin.Base using (fzero; fsuc)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SphericalInitialLifts as Spherical
import StemSeven.NinthRelation as W

private
  module MooreColumn where
    -- Adapted from StemSeven.MooreColumn for the seventh stem.

    -- On the actual degree-two cone in dimension 16, every lower-degree
    -- summand disappears. The ninth relation reduces to Sq¹
    -- of their top coordinate. This is a geometric two-cell computation.
    open import Cubical.Data.Nat.Order using (<→≢)
    open import Cubical.Data.List.Base using ([]; _∷_)
    open import Cubical.Algebra.AbGroup.Base
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; 0ₕ∙)
    open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
    import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Support
    import HopfInvariantOne.Geometry.PositiveWordOnZero as Zero

    module C = Cof.PointedArrow (Spherical.Initial.twice 14)
    private
      module V = Support.At 15 15 (Spherical.Initial.twice 14)
      module H = AbGroupStr (coHomRedGr 17 ℤ/2 C.Cofiber .snd)
      squares = CohomologySquares C.Cofiber
      add-zero : {x y : coHomRedGr 17 ℤ/2 C.Cofiber .fst}
        → x ≡ H.0g → y ≡ H.0g → x H.+ y ≡ H.0g
      add-zero p q = cong₂ H._+_ p q ∙ H.+IdR H.0g

    first : (g : W.E.Generators squares)
      → W.E.evaluate squares g W.r9 ≡ SqRed⁺ 16 1 (g W.i₈)
    first g = cong (H._+_ _) (add-zero z12 (add-zero z9 (add-zero z10 refl))) ∙ H.+IdR _
      where
      z12 : SqRed⁺ 13 4 (SqRed⁺ 12 1 (g W.i₄)) ≡ H.0g
      z12 = Zero.At.on-zero C.Cofiber 12 (4 ∷ 1 ∷ []) (g W.i₄)
        (V.vanishes 10 (<→≢ (4 , refl)) (<→≢ (3 , refl)) _)
      z9 : SqRed⁺ 9 8 (g W.i₁) ≡ H.0g
      z9 = Zero.At.on-zero C.Cofiber 9 (8 ∷ []) (g W.i₁)
        (V.vanishes 7 (<→≢ (7 , refl)) (<→≢ (6 , refl)) _)
      z10 : SqRed⁺ 10 7 (g W.i₂) ≡ H.0g
      z10 = Zero.At.on-zero C.Cofiber 10 (7 ∷ []) (g W.i₂)
        (V.vanishes 8 (<→≢ (6 , refl)) (<→≢ (5 , refl)) _)

-- Adapted from StemThree.LowTowerDetection for the seventh stem.

-- Actual cohomological readouts of the first lift and its doubled
-- lift. Realization data consists of maps produced by exactness.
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
import StemSeven.SquareObservations as First
import StemSeven.SecondClass as Second

import StemThree.MooreSquareReadout as Moore

module At (r : First.Stage.R.RealizationData) (s : Second.At.Realization r) where
  module I = First.I
  module F = First.Stage.R.Chosen r
  e8 : coHomRed 16 ℤ/2 I.S.next
  e8 = ST.∣ r .fst W.i₈ ∣₂
  r9 : coHomRed 16 ℤ/2 F.S.next
  r9 = s .fst
  twice = Spherical.Initial.twice 14

  module Initial (f : S₊∙ 16 →∙ S₊∙ 9)
    (witness : Witness.Witness (cofib∙ (f .fst)) 9 8 (1 , refl))
    (y : S₊∙ 16 →∙ I.S.next) (square : I.S.projection ∘∙ y ≡ f) where
    private
      module C = Cof.PointedArrow f
      module M = Square.At f I.S.projection y (idfun∙ (S₊∙ 9))
        (λ x → cong (λ z → z .fst x) (sym square))
      module E = LES.Sequence f ℤ/2 16
      module D = Detect.At 7 15 8 (7 , refl) (1 , refl) f
      v : coHomRed 9 ℤ/2 C.Cofiber
      v = coHomFun∙ 9 M.map First.u
      restriction : coHomFun∙ 9 I.C.quotient First.u ≡ Sphere.Top.generator 9
      restriction = cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 9) refl)
      bottom : coHomFun∙ 9 C.quotient v ≡ Sphere.Top.generator 9
      bottom = Exact.Functor.compose ℤ/2 9 C.quotient M.map First.u
        ∙ Exact.Functor.homotopy ℤ/2 9 (M.map ∘∙ C.quotient) I.C.quotient (λ _ → refl) First.u
        ∙ restriction
      nonzero : ¬ (Sq.SqRed⁺ 9 8 v ≡ 0ₕ∙ 17)
      nonzero = D.detects witness v (λ z → Sphere.Top.nonzero 9 (sym bottom ∙ z))
    detects : ¬ (coHomFun∙ 16 y e8 ≡ 0ₕ∙ 16)
    detects null = nonzero (sym (Sq.SqRed⁺-natural 9 8 M.map First.u)
      ∙ cong (coHomFun∙ 17 M.map) (sym (r .snd W.i₈))
      ∙ M.In.connecting-square ℤ/2 16 e8
      ∙ cong (E.connecting .fst) null ∙ IsGroupHom.pres1 (E.connecting .snd))

  module Double (y : S₊∙ 16 →∙ I.S.next) (z : S₊∙ 16 →∙ F.S.next)
    (square : F.S.projection ∘∙ z ≡ y ∘∙ twice) where
    private
      module M = Moore.At 14 F.S.projection y z square
      a = F.layer-generator W.i₈
      relation : coHomFun∙ 17 M.S.map (M.connecting r9)
        ≡ Sq.SqRed⁺ 16 1 (coHomFun∙ 16 M.S.map a)
      relation = cong (coHomFun∙ 17 M.S.map) (Moore.same-degree (M.E.connecting .fst r9) M.output-path)
        ∙ cong (coHomFun∙ 17 M.S.map) (s .snd)
        ∙ W.E.map-evaluation (Real.pullback M.S.map) F.layer-generator W.r9
        ∙ MooreColumn.first (λ j → coHomFun∙ (First.degree j) M.S.map (F.layer-generator j))
    detects : ¬ (coHomFun∙ 16 y e8 ≡ 0ₕ∙ 16)
      → ¬ (coHomFun∙ 16 z r9 ≡ 0ₕ∙ 16)
    detects nz = M.detects-pulled a r9 relation
      (λ p → nz (sym (cong (coHomFun∙ 16 y) (F.generator-restriction W.i₈)) ∙ p))
