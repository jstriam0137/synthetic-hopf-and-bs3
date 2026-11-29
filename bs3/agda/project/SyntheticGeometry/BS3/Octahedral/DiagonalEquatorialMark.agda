{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalEquatorialMark where

-- Full equatorial vertex square for the retained diagonal chart cocycle.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inr; isSet⊎)
open import Cubical.Data.Unit using (Unit; tt; isSetUnit)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Join as J
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.ParametricEquatorialMark as Cube
import SyntheticGeometry.BS3.Cellular.CoordinatedAntipode as Coordinated
import SyntheticGeometry.BS3.Octahedral.DiagonalAntipode as Anti
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorReadback as Read
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (two-set)

module Chart (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side)
  (shapes : PT.∥ A ≃ S.Axis ∥₁) (sides : PT.∥ Side ≃ Bool ∥₁)
  (signs : (j : A) → PT.∥ L j ≃ Bool ∥₁) where
  module Motion = Coordinated.Family A Side L k sides signs
    using (Parameters; origin-parameters; signed-loop; sphere; pole; module Reflection; module Flip)
  module M = Anti.Chart A Side L k shapes sides signs
    using (equator; chart; equator-reflection; commutes; commutes-computes; module Naturality)
  module R = Motion.Reflection using (reversal; vertex-along; flip-vertex; antipode-vertex)
  module C = Read.Chart A Side L k shapes sides using (ZeroNodes; equatorial; module Label)
  module K = Cube.Natural Motion.sphere Motion.pole M.equator M.chart using (marked)

  Zero : Motion.Parameters → Type
  Zero p = Read.Chart.ZeroNodes A (Motion.pole p) (p .snd .fst) (p .snd .snd) shapes (p .fst .snd)
  color : (p : Motion.Parameters) → S.Incidence.Vertex A (p .snd .fst) → Motion.pole p ⊎ Unit
  color p = Read.Chart.Label.color A (Motion.pole p) (p .snd .fst) (p .snd .snd) shapes (p .fst .snd)

  module At (z : C.ZeroNodes) (zero-flip : C.Label.color (R.flip-vertex (z .fst)) ≡ inr tt) where
    flipped : C.ZeroNodes
    flipped = R.flip-vertex (z .fst) , zero-flip
    zero-along : PathP (λ t → Zero (Motion.signed-loop t)) z flipped
    zero-along t = R.vertex-along (z .fst) t ,
      isProp→PathP (λ t → isSet⊎ (two-set (Motion.signed-loop t .fst .snd)) isSetUnit
        (color (Motion.signed-loop t) (R.vertex-along (z .fst) t)) (inr tt)) (z .snd) zero-flip t
    sphere-along : PathP (λ t → Motion.sphere (Motion.signed-loop t))
      (P.realization-vertex (z .fst)) (P.realization-vertex (flipped .fst))
    sphere-along t = P.realization-vertex {P = F.Signed.presentation A (R.reversal t)}
      (R.vertex-along (z .fst) t)
    equator-along : PathP (λ t → M.equator (Motion.signed-loop t)) (G.vertex z) (G.vertex flipped)
    equator-along t = G.vertex (zero-along t)
    equator-path : M.equator-reflection .fst (G.vertex z) ≡ G.vertex flipped
    equator-path = fromPathP equator-along
    reading : PathP (λ t → M.chart (Motion.signed-loop t) .fst (sphere-along t) ≡ J.inr (equator-along t))
      (C.equatorial z) (C.equatorial flipped)
    reading t = Read.Chart.equatorial A (Motion.pole (Motion.signed-loop t))
      (Motion.signed-loop t .snd .fst) (Motion.signed-loop t .snd .snd)
      shapes (Motion.signed-loop t .fst .snd) (zero-along t)

    cap = M.chart Motion.origin-parameters .fst
    post = J.join→ Motion.Flip.flip (M.equator-reflection .fst)
    abstract
      square : cong cap (R.antipode-vertex (z .fst)) ∙ C.equatorial flipped
        ≡ M.commutes (P.realization-vertex (z .fst))
          ∙ (cong post (C.equatorial z) ∙ cong J.inr equator-path)
      square = K.marked Motion.signed-loop sphere-along equator-along
          (C.equatorial z) (C.equatorial flipped) reading
        ∙ Cube.change-poles (uaβ Motion.Flip.equivalence)
          (M.Naturality.natural Motion.signed-loop (P.realization-vertex (z .fst)))
          (C.equatorial z) equator-path
        ∙ cong (_∙ (cong post (C.equatorial z) ∙ cong J.inr equator-path))
          (sym (M.commutes-computes (P.realization-vertex (z .fst))))
