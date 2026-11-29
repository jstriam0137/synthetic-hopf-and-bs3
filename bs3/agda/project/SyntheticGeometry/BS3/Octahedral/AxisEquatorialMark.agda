{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.AxisEquatorialMark where

-- The retained axial chart cocycle, read on an actual equatorial vertex.
-- The whole square is produced from its dependent parametric reading.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inr; isSet⊎)
open import Cubical.Data.Unit using (tt; isSetUnit)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Join as J
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Cellular.ParametricEquatorialMark as Cube
import SyntheticGeometry.BS3.Octahedral.AxisAntipode as Anti
import SyntheticGeometry.BS3.Octahedral.AxisEquatorReadback as Read
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Signed
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (two-set)

module Chart (A : Type) (L : A → Type) (i : A)
  (shapes : PT.∥ A ≃ S.Axis ∥₁) (signs : (j : A) → PT.∥ L j ≃ Bool ∥₁) where
  module M = Anti.Chart A L i shapes signs
    using (Parameters; origin-parameters; signed-loop; sphere; pole; equator; chart;
      equator-reflection; commutes; commutes-computes; module Naturality)
  module R = Signed.Signed A L signs using (reversal; vertex-along; flip-vertex; antipode-vertex)
  module C = Read.Chart A L i shapes signs using (ZeroNodes; equatorial; module Label)
  module K = Cube.Natural M.sphere M.pole M.equator M.chart using (marked)

  Zero : M.Parameters → Type
  Zero p = Read.Chart.ZeroNodes A (p .fst) i shapes (p .snd)
  color : (p : M.Parameters) → S.Incidence.Vertex A (p .fst) → M.pole p Cubical.Data.Sum.⊎ Cubical.Data.Unit.Unit
  color p = Read.Chart.Label.color A (p .fst) i shapes (p .snd)

  module At (z : C.ZeroNodes) (zero-flip : C.Label.color (R.flip-vertex (z .fst)) ≡ inr tt) where
    flipped : C.ZeroNodes
    flipped = R.flip-vertex (z .fst) , zero-flip
    zero-along : PathP (λ t → Zero (M.signed-loop t)) z flipped
    zero-along t = R.vertex-along (z .fst) t ,
      isProp→PathP (λ t → isSet⊎ (two-set (M.signed-loop t .snd i)) isSetUnit
        (color (M.signed-loop t) (R.vertex-along (z .fst) t)) (inr tt)) (z .snd) zero-flip t
    sphere-along : PathP (λ t → M.sphere (M.signed-loop t))
      (P.realization-vertex (z .fst)) (P.realization-vertex (flipped .fst))
    sphere-along t = P.realization-vertex {P = F.Signed.presentation A (R.reversal t)}
      (R.vertex-along (z .fst) t)
    equator-along : PathP (λ t → M.equator (M.signed-loop t)) (G.vertex z) (G.vertex flipped)
    equator-along t = G.vertex (zero-along t)
    equator-path : M.equator-reflection .fst (G.vertex z) ≡ G.vertex flipped
    equator-path = fromPathP equator-along
    reading : PathP (λ t → M.chart (M.signed-loop t) .fst (sphere-along t) ≡ J.inr (equator-along t))
      (C.equatorial z) (C.equatorial flipped)
    reading t = Read.Chart.equatorial A (M.signed-loop t .fst) i shapes (M.signed-loop t .snd) (zero-along t)

    cap = M.chart M.origin-parameters .fst
    post = J.join→ (Two.Swap.flip (L i) (signs i)) (M.equator-reflection .fst)
    abstract
      square : cong cap (R.antipode-vertex (z .fst)) ∙ C.equatorial flipped
        ≡ M.commutes (P.realization-vertex (z .fst))
          ∙ (cong post (C.equatorial z) ∙ cong J.inr equator-path)
      square = K.marked M.signed-loop sphere-along equator-along
          (C.equatorial z) (C.equatorial flipped) reading
        ∙ Cube.change-poles (uaβ (Two.Swap.equivalence (L i) (signs i)))
          (M.Naturality.natural M.signed-loop (P.realization-vertex (z .fst)))
          (C.equatorial z) equator-path
        ∙ cong (_∙ (cong post (C.equatorial z) ∙ cong J.inr equator-path))
          (sym (M.commutes-computes (P.realization-vertex (z .fst))))
