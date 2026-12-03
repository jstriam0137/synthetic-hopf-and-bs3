{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17AntecedentFromLayer where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.Degree17SecondLayerExpressions as Col
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr

private
  module I = Sphere.Initial 59 using (module S; module C; restriction-zero)
  F = I.S.next
  C = I.C.Cofiber
  f = I.S.projection
  module P (d : ℕ) = LES.Sequence f ℤ/2 d using (connecting; connecting-injective-if-restriction-zero)
  src = R.CohomologySquares F
  dst = Gr.shift (R.CohomologySquares C)
  δ : Gr.SquareMap src dst
  δ .Gr.SquareMap.component = P.connecting
  δ .Gr.SquareMap.commutes d i x = sym (Sq.Connecting.Sq-connecting f d i x)
  module E = Col.E

-- The single cohomological degree on the actual initial cofiber which suffices.
LayerSpan = (x : coHomRed 76 ℤ/2 C) → PT.∥ Σ[ t ∈ E.Term 75 ] E.evaluate dst (Five.At.square 59) t ≡ x ∥₁

module At (r : Five.At.Stage.R.RealizationData 59) where
  observations : E.Generators src
  observations j = ST.∣ r .fst j ∣₂
  abstract
    covers : LayerSpan → (y : coHomRed 75 ℤ/2 F) → PT.∥ Σ[ t ∈ E.Term 75 ] E.evaluate src observations t ≡ y ∥₁
    covers span y = PT.map (λ { (t , e) → t , isInjective→isMono (P.connecting 75) (P.connecting-injective-if-restriction-zero 75
      (I.restriction-zero 75)) {x = E.evaluate src observations t} {y = y} (E.map-evaluation δ observations t
        ∙ E.generators-evaluation dst _ _ (r .snd) t ∙ e) }) (span (P.connecting 75 .fst y))
