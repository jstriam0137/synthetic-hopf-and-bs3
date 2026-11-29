{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.FlagNormalChart where

-- The marked normal/diagonal coordinate chart on the actual axial equator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Physical.SquareSubdivision as Sub
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)
import SyntheticGeometry.BS3.Octahedral.FlagNormal as N
import SyntheticGeometry.BS3.Octahedral.FlagNormalLabels as L
import SyntheticGeometry.BS3.Octahedral.AxisEquator as E
import SyntheticGeometry.BS3.Octahedral.AxisPolar as A

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Labels = L.Marked U i d using (sides; nodes; edges; source-square; target-square)
  module Square = Sub.Subdivision Bool (Signs U i) using (diagram; equivalence; left-beta; right-beta)
  module Equator = E.Coordinates U i using (diagram; subdivision; subdivision-vertex; module Raw)
  target-square : (z : R.Edges Square.diagram)
    → Labels.nodes .fst (R.target Square.diagram z) ≡ R.target Equator.diagram (Labels.edges .fst z)
  target-square ((b , x) , true) = Labels.target-square ((b , x) , true)
  target-square ((b , x) , false) = Labels.target-square ((b , x) , false)
  module Relabel = R.Relabel Square.diagram Equator.diagram Labels.nodes Labels.edges
    Labels.source-square target-square using (equivalence; vertex-beta)

  equivalence : J.join Bool (Signs U i) ≃ A.axis-equator U i
  equivalence = compEquiv (invEquiv Square.equivalence)
    (compEquiv Relabel.equivalence Equator.subdivision)

  at-normal : (b : Bool)
    → equivalence .fst (J.inl b)
      ≡ G.vertex (Equator.Raw.node (inr (Labels.sides .fst (inl b))))
  at-normal b = cong (Equator.subdivision .fst ∘ Relabel.equivalence .fst) (Square.left-beta b)
    ∙ cong (Equator.subdivision .fst) (Relabel.vertex-beta (inr (inl b)))
    ∙ Equator.subdivision-vertex (inr (Labels.sides .fst (inl b)))

  at-diagonal-side : (s : Signs U i)
    → equivalence .fst (J.inr s)
      ≡ G.vertex (Equator.Raw.node (inr (Labels.sides .fst (inr s))))
  at-diagonal-side s = cong (Equator.subdivision .fst ∘ Relabel.equivalence .fst) (Square.right-beta s)
    ∙ cong (Equator.subdivision .fst) (Relabel.vertex-beta (inr (inr s)))
    ∙ Equator.subdivision-vertex (inr (Labels.sides .fst (inr s)))
