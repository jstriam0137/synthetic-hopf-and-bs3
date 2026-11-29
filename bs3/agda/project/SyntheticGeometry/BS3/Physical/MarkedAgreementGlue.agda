{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.MarkedAgreementGlue where

-- Assemble exact marked chart comparisons before any finite geometry
-- is substituted.  The common drawing carries the complete endpoint paths.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Physical.MarkedMaps as P
import SyntheticGeometry.BS3.Polar.MarkedEquivalences as M

module Charts {ℓ ℓ′ : Level} {X : Type ℓ} {Y : Type ℓ′}
  (src : Bool → X) (dst : Bool → Y) where
  underlying : M.Hom src dst → P.Maps src dst
  underlying (e , marks) = e .fst , marks
  abstract
    glue : (axis diagonal : M.Hom src dst)
      (first second : P.Maps src dst)
      → P.Compare first (underlying axis)
      → P.Compare first second
      → P.Compare second (underlying diagonal)
      → axis ≡ diagonal
    glue axis diagonal first second left common right =
      M.functions axis diagonal (combined .fst) (combined .snd)
      where
      combined : P.Compare (underlying axis) (underlying diagonal)
      combined = P.compose (P.reverse left) (P.compose common right)

    through : (axis diagonal actual-axis actual-diagonal : M.Hom src dst)
      → axis ≡ actual-axis → diagonal ≡ actual-diagonal
      → (first second : P.Maps src dst)
      → P.Compare first (underlying actual-axis)
      → P.Compare first second
      → P.Compare second (underlying actual-diagonal)
      → axis ≡ diagonal
    through axis diagonal actual-axis actual-diagonal axis-read diagonal-read first second left common right =
      axis-read ∙ glue actual-axis actual-diagonal first second left common right ∙ sym diagonal-read

    calibrated : (axis diagonal actual-axis fixed-diagonal actual-diagonal : M.Hom src dst)
      → axis ≡ actual-axis → diagonal ≡ fixed-diagonal → fixed-diagonal ≡ actual-diagonal
      → (first second raw-axis raw-diagonal : P.Maps src dst)
      → P.Compare first raw-axis → P.Compare first second → P.Compare second raw-diagonal
      → raw-axis ≡ underlying actual-axis → raw-diagonal ≡ underlying actual-diagonal
      → axis ≡ diagonal
    calibrated axis diagonal actual-axis fixed-diagonal actual-diagonal axis-read diagonal-read gauge
      first second raw-axis raw-diagonal left common right axis-output diagonal-output =
      through axis diagonal actual-axis actual-diagonal axis-read (diagonal-read ∙ gauge) first second
        (P.compose left (P.from-path axis-output)) common (P.compose right (P.from-path diagonal-output))
