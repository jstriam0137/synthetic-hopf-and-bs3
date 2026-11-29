{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.DiagonalAntipode where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Join as J
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Anti
import SyntheticGeometry.BS3.Octahedral.DiagonalPolar as DP
open import SyntheticGeometry.BS3.Cellular.ParametricJoinChart
import SyntheticGeometry.BS3.Cellular.CoordinatedAntipode as CA
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation

module Chart (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side)
  (shapes : PT.∥ A ≃ S.Axis ∥₁) (sides : PT.∥ Side ≃ Bool ∥₁)
  (signs : (j : A) → PT.∥ L j ≃ Bool ∥₁) where
  module Original = DP.Chart A Side L k shapes sides
  module Motion = CA.Family A Side L k sides signs
  open Motion

  equator : Parameters → Type
  equator p = DP.Chart.Equator A (pole p) (fst (snd p)) (snd (snd p)) shapes (snd (fst p))
  chart : (p : Parameters) → sphere p ≃ J.join (pole p) (equator p)
  chart p = DP.Chart.equivalence A (pole p) (fst (snd p)) (snd (snd p)) shapes (snd (fst p))

  equator-reflection : Original.Equator ≃ Original.Equator
  equator-reflection = pathToEquiv (cong equator signed-loop)

  module Naturality = Natural sphere pole equator chart

  abstract
    natural-readback : (x : sphere origin-parameters)
      → fst (chart origin-parameters) (subst sphere signed-loop x)
        ≡ J.join→ (subst pole signed-loop) (subst equator signed-loop)
          (fst (chart origin-parameters) x)
    natural-readback = Naturality.natural signed-loop

    pole-readback : (y : J.join Side Original.Equator)
      → J.join→ (subst pole signed-loop) (fst equator-reflection) y
        ≡ J.join→ Flip.flip (fst equator-reflection) y
    pole-readback = join-homotopy
      {A = Side} {B = Original.Equator} {C = Side} {D = Original.Equator}
      {f = subst pole signed-loop} {f' = Flip.flip}
      {g = fst equator-reflection} {g' = fst equator-reflection}
      (uaβ Flip.equivalence) (λ _ → refl)

    commutes : (x : F.Signed.ConeRealization A L)
      → fst Original.equivalence (fst Reflection.antipode x)
        ≡ J.join→ Flip.flip (fst equator-reflection) (fst Original.equivalence x)
    commutes x = natural-readback x ∙ pole-readback (fst Original.equivalence x)

    commutes-computes : (x : F.Signed.ConeRealization A L)
      → commutes x ≡ Naturality.natural signed-loop x
        ∙ join-homotopy (uaβ Flip.equivalence) (λ _ → refl)
          (fst Original.equivalence x)
    commutes-computes x = refl

    equator-involution : (x : Original.Equator)
      → fst equator-reflection (fst equator-reflection x) ≡ x
    equator-involution = transport-involution equator signed-loop signed-loop-twice
