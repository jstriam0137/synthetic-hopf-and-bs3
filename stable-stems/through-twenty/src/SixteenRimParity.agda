{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenRimParity where

-- A choice-free quotient of the stable sixteenth stem. It is
-- nonzero on any stabilization with Hopf value ν on S¹⁴,
-- and zero precisely on classes desuspending to S¹³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.Third using (third-stem-at-one)
open import StableStems.Range using (module Stem)
open import LowProducts using (η; ν)
open import SixteenRimDouble using (H₁₄; A₁₄; module J; module C)
open import SixteenRimCorrection using (t; b; high)
open import SixteenLowerPassage using (A₁₃; E₁₃)
open import SixteenThroughTwelve using (onward; kernel)
open import SixteenUpperParity using (from-fourteen; Stable)
open import ThreeByThree using (send)
open import SuspensionComposition using (iterate)
import JamesDifferential
import FifteenUpperClosed
import FifteenThroughThirteen
import SeventeenSection
import SixteenRimColumn
import OmegaFourteen
import ReadPrecomposition
open IsGroupHom

from-thirteen = compGroupHom E₁₃ from-fourteen

private
  module A = SixteenRimColumn.At FifteenUpperClosed.mono using (all)
  module P = ReadPrecomposition.Pre 28 27 12 (η 25) using (natural; pull)
  module H = GroupStr (snd J.Z)
  module V = GroupStr (snd A₁₄)
  module S = GroupStr (snd Stable)

  abstract
    zero : (x : fst A₁₄) → isInKer from-fourteen x → isInKer t (fst H₁₄ x)
    zero x k = send {n = 12} H₁₄ x (A.all x (kernel x k))

  module D = JamesDifferential.Along.Onto from-fourteen (compGroupHom H₁₄ t) zero onward
    using (hom; triangle)

parity = D.hom
right : fst (Stem.G 15 0) → fst Stable
right x = P.pull 5 (fst (iterate 31 16 1) x)
open D public using (triangle)

abstract
  marked : (x : fst A₁₄) → fst H₁₄ x ≡ ST.∣ ν 20 ∣₂ → fst parity (fst from-fourteen x) ≡ b
  marked x p = triangle x ∙ cong (fst t) (p ∙ sym (third-stem-at-one 20))

  hit : T.∥ Σ[ x ∈ fst Stable ] fst parity x ≡ b ∥₁
  hit = T.map (λ { (v , p) → fst from-fourteen v , marked v p }) OmegaFourteen.exists

  off : (x : fst A₁₃) → isInKer parity (fst from-thirteen x)
  off x = triangle (fst E₁₃ x) ∙ cong (fst t) (J.suspends x) ∙ pres1 (snd t)

  exact : (x : fst Stable) → isInKer parity x → isInIm from-thirteen x
  exact x k = T.rec T.squash₁ (λ { (v , p) → T.rec T.squash₁
    (λ { (u , z , r) → T.map (λ { (a , q) → a , cong (fst from-fourteen) q
      ∙ pres· (snd from-fourteen) v (V.inv u)
      ∙ cong₂ S._·_ p (presinv (snd from-fourteen) u ∙ cong S.inv
        (cong (fst SeventeenSection.from-fifteen) z ∙ pres1 (snd SeventeenSection.from-fifteen)))
      ∙ cong (x S.·_) (sym (S.·IdR _) ∙ S.·InvL _) ∙ S.·IdR _ })
      (J.exact (v V.· V.inv u) (pres· (snd H₁₄) v (V.inv u)
        ∙ cong₂ H._·_ (sym r) (presinv (snd H₁₄) u) ∙ H.·InvR _)) })
    (high _ (sym (triangle v) ∙ cong (fst parity) p ∙ k)) }) (onward x)

  by-eta : (x : fst (Stem.G 15 0)) → isInKer parity (right x)
  by-eta x = let e = fst FifteenThroughThirteen.stable
                 v = invEq e x
    in cong (fst parity) (cong right (sym (secEq e x)) ∙ sym (P.natural 5 v))
      ∙ off (P.pull 0 v)
