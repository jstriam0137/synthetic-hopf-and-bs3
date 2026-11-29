{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalMixedEquatorReadback where

-- The mixed polygon's retained subdivision, read at its actual signed
-- vertices.  The inverse consensus comparison is kept in the path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Octahedral.DiagonalMixed as M
import SyntheticGeometry.BS3.Octahedral.DiagonalMixedSubdivision as Sub
import SyntheticGeometry.BS3.Octahedral.DiagonalEquator as E
import SyntheticGeometry.BS3.Polar.MixedCompressionCoordinates as C

module Chart (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side)
  (shapes : PT.∥ A ≃ S.Axis ∥₁) (sides : PT.∥ Side ≃ Bool ∥₁) where
  module Model = M.Model A Side L (λ j → k j .fst) using (Node; Polygon)
  module Original = E.Chart A Side L k shapes sides using (subdivision; subdivision-vertex; module Model)
  module Coordinates = C.Coordinates A Side L k shapes sides
    using (literal; inverse-reading; module Compare)

  zero : Model.Node → Original.Model.ZeroNodes
  zero v = Original.Model.node (Coordinates.Compare.node-from v)
  subdivision : Model.Polygon ≃ E.Chart.Original.Equator A Side L k shapes sides
  subdivision = Sub.subdivision A Side L k shapes sides
  abstract
    vertex : (v : Model.Node) → subdivision .fst (G.vertex v) ≡ G.vertex (zero v)
    vertex v = Sub.subdivision-readback A Side L k shapes sides (G.vertex v)
      ∙ cong (Original.subdivision .fst) (Coordinates.inverse-reading (G.vertex v))
      ∙ Original.subdivision-vertex (Coordinates.Compare.node-from v)

    vertex-computes : (v : Model.Node)
      → vertex v ≡ Sub.subdivision-readback A Side L k shapes sides (G.vertex v)
        ∙ cong (Original.subdivision .fst) (Coordinates.inverse-reading (G.vertex v))
        ∙ Original.subdivision-vertex (Coordinates.Compare.node-from v)
    vertex-computes v = refl
