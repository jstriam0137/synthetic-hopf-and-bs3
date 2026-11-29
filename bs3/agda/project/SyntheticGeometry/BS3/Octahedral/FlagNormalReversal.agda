{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.FlagNormalReversal where

-- The actual normal chart intertwines the original signed-antipode
-- monodromy with reversal of both normal-circle coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Data.Bool using (Bool; true; false; not; isSetBool)
open import Cubical.Data.Sum using (_⊎_; inl; inr; isSet⊎)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphFunctor as GF
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Physical.SquareLabels as SQ
import SyntheticGeometry.BS3.Physical.SquareSubdivision as Sub
import SyntheticGeometry.BS3.Physical.SquareSubdivisionNaturality as SN
import SyntheticGeometry.BS3.Physical.GraphRelabelFunctor as RF
import SyntheticGeometry.BS3.Physical.NormalCoordinateReversal as FiniteCore
import SyntheticGeometry.Octahedral.SignedFlags as Signed
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape; two-set)
import SyntheticGeometry.BS3.Octahedral.FlagNormalLabels as L
import SyntheticGeometry.BS3.Octahedral.FlagNormalChart as N
import SyntheticGeometry.BS3.Octahedral.AxisEquator as E
import SyntheticGeometry.BS3.Octahedral.AxisAntipode as A
import SyntheticGeometry.BS3.Octahedral.AxisPolygonMonodromy as M

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  Sign = Signs U i
  module Swap = Two.Swap Sign (signs-locally U i) using (flip; involution)
  module Label = SQ.Labels Sign (signs-locally U i) using (flip)
  module Labels = L.Marked U i d using (labels; transfer; corners; sides; nodes; edges; source-square)
  module Chart = N.Marked U i d using (equivalence; target-square; module Relabel)
  module Equator = E.Coordinates U i using (diagram; subdivision)
  module Square = Sub.Subdivision Bool Sign using (Node; Dart; Graph; diagram; equivalence)
  module Small = SN.Natural Bool Sign not Swap.flip using (node; dart; morphism; inverse-natural)
  module Motion = M.Chart (Axes U) (Signs U) i (torsor-shape U) (signs-locally U)
    using (flip-node; flip-dart; reflect; raw; raw-sets; raw-reflection; subdivision; module Anti)

  module Finite = FiniteCore.Coordinates (Signed.OtherAxis (Axes U) i) Sign (λ j → Signs U (fst j))
    (signs-locally U i) (λ j → signs-locally U (fst j)) Labels.labels Labels.transfer
    using (corner-commutes; side-commutes; dart-commutes)

  node-commutes : (v : Square.Node)
    → Motion.flip-node (Labels.nodes .fst v) ≡ Labels.nodes .fst (Small.node v)
  node-commutes (inl (b , x)) = cong inl (Finite.corner-commutes b x)
  node-commutes (inr (inl b)) = cong inr (Finite.side-commutes (inl b))
  node-commutes (inr (inr x)) = cong inr (Finite.side-commutes (inr x))

  dart-commutes : (e : Square.Dart)
    → Motion.flip-dart (Labels.edges .fst e) ≡ Labels.edges .fst (Small.dart e)
  dart-commutes ((b , x) , true) = Finite.dart-commutes ((b , x) , true)
  dart-commutes ((b , x) , false) = Finite.dart-commutes ((b , x) , false)

  private
    set-square : isSet Square.Node
    set-square = isSet⊎ (isSet× isSetBool (two-set (signs-locally U i)))
      (isSet⊎ isSetBool (two-set (signs-locally U i)))
  module Relabel = RF.Relabel Square.diagram Equator.diagram set-square
    (Motion.raw-sets Motion.Anti.origin-parameters) Labels.nodes Labels.edges
    Labels.source-square Chart.target-square using (module Square)
  module Commuting = Relabel.Square Small.morphism Motion.reflect node-commutes dart-commutes
    using (commutes)

  abstract
    axial-reversal : (x : J.join Bool Sign)
      → A.axis-equator-reflection U i .fst (Chart.equivalence .fst x)
        ≡ Chart.equivalence .fst (J.join→ not Swap.flip x)
    axial-reversal x = substCommSlice Motion.raw Motion.Anti.equator
        (λ p → Motion.subdivision p .fst) Motion.Anti.signed-loop y
      ∙ cong (Equator.subdivision .fst)
        (Motion.raw-reflection y ∙ Commuting.commutes w
          ∙ cong (Chart.Relabel.equivalence .fst) (Small.inverse-natural x))
      where
      w : Square.Graph
      w = invEq Square.equivalence x
      y : R.Realization Equator.diagram
      y = Chart.Relabel.equivalence .fst w

    inverse-reversal : (x : R.Realization (E.Coordinates.Restriction.colored-diagram U i))
      → invEq Chart.equivalence (A.axis-equator-reflection U i .fst x)
        ≡ J.join→ not Swap.flip (invEq Chart.equivalence x)
    inverse-reversal x = cong (invEq Chart.equivalence)
        (sym (cong (A.axis-equator-reflection U i .fst) (secEq Chart.equivalence x))
          ∙ axial-reversal (invEq Chart.equivalence x))
      ∙ retEq Chart.equivalence (J.join→ not Swap.flip (invEq Chart.equivalence x))
