{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.FlagGraphGroupoid where

-- The literal original 26-vertex/72-edge graph has explicit paths to
-- all vertices. The bouquet retraction proves asphericity before any
-- chamber is attached, then ordinary presentation transport gives the
-- same theorem for every actual rotation torsor.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.Octahedral.NumericPresentation as N
import SyntheticGeometry.Octahedral.ChamberDual as D
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
open import SyntheticGeometry.BS3.Octahedral.RotationDegreeCoordinates using (Presentation; number-path)
import SyntheticGeometry.BS3.Physical.GraphGroupoid as K

NumericGraph : Type₀
NumericGraph = G.Graph N.Vertex N.Edge N.source N.target

paths : (v : N.Vertex) → Path NumericGraph (G.vertex N.V-v00) (G.vertex v)
paths N.V-v00 = refl
paths N.V-e100 = G.edge N.E-a1000
paths N.V-e101 = G.edge N.E-a1010
paths N.V-e200 = G.edge N.E-a2000
paths N.V-e201 = G.edge N.E-a2010
paths N.V-f000 = G.edge N.E-c0000
paths N.V-f010 = G.edge N.E-c0100
paths N.V-f001 = G.edge N.E-c0010
paths N.V-f011 = G.edge N.E-c0110
paths N.V-v20 = G.edge N.E-a1000 ∙ sym (G.edge N.E-a1002)
paths N.V-v21 = G.edge N.E-a1010 ∙ sym (G.edge N.E-a1012)
paths N.V-v10 = G.edge N.E-a2000 ∙ sym (G.edge N.E-a2001)
paths N.V-v11 = G.edge N.E-a2010 ∙ sym (G.edge N.E-a2011)
paths N.V-e000 = G.edge N.E-c0000 ∙ sym (G.edge N.E-b0000)
paths N.V-e010 = G.edge N.E-c0100 ∙ sym (G.edge N.E-b0100)
paths N.V-e001 = G.edge N.E-c0010 ∙ sym (G.edge N.E-b0010)
paths N.V-e011 = G.edge N.E-c0110 ∙ sym (G.edge N.E-b0110)
paths N.V-e110 = G.edge N.E-a1000 ∙ sym (G.edge N.E-a1002) ∙ G.edge N.E-a1102
paths N.V-f100 = G.edge N.E-a1000 ∙ sym (G.edge N.E-a1002) ∙ G.edge N.E-c1002
paths N.V-f110 = G.edge N.E-a1000 ∙ sym (G.edge N.E-a1002) ∙ G.edge N.E-c1102
paths N.V-e111 = G.edge N.E-a1010 ∙ sym (G.edge N.E-a1012) ∙ G.edge N.E-a1112
paths N.V-f101 = G.edge N.E-a1010 ∙ sym (G.edge N.E-a1012) ∙ G.edge N.E-c1012
paths N.V-f111 = G.edge N.E-a1010 ∙ sym (G.edge N.E-a1012) ∙ G.edge N.E-c1112
paths N.V-e210 = G.edge N.E-a2000 ∙ sym (G.edge N.E-a2001) ∙ G.edge N.E-a2101
paths N.V-e211 = G.edge N.E-a2010 ∙ sym (G.edge N.E-a2011) ∙ G.edge N.E-a2111
paths N.V-v01 = G.edge N.E-a1000 ∙ sym (G.edge N.E-a1002) ∙ G.edge N.E-a1102 ∙ sym (G.edge N.E-a1100)

numeric-is-groupoid : isGroupoid NumericGraph
numeric-is-groupoid = K.Graph.graph-is-groupoid N.source N.target D.edge-discrete
  (G.vertex N.V-v00) paths

abstract
  flag-graph-is-groupoid : (U : C.Base) → isGroupoid (P.Graph (Presentation U))
  flag-graph-is-groupoid U = PT.rec isPropIsGroupoid
    (λ p → subst (λ F → isGroupoid (P.Graph F))
      (number-path ∙ cong Presentation p) numeric)
    (C.T.path-from-origin U)
    where
    numeric : isGroupoid (P.Graph N.presentation)
    numeric = isOfHLevelRespectEquiv 3
      (invEquiv (G.FlagGraph.graph-equiv N.presentation)) numeric-is-groupoid

  plain-graph-is-groupoid : (U : C.Base)
    → isGroupoid (G.FlagGraph.Plain (Presentation U))
  plain-graph-is-groupoid U = isOfHLevelRespectEquiv 3
    (G.FlagGraph.graph-equiv (Presentation U)) (flag-graph-is-groupoid U)
