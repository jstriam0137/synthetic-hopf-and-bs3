{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.VertexStars where

-- Uniform closed stars of the actual signed flag family, obtained by
-- transporting the literal numeric star certificates through its native
-- presentation path.  Their links are the intrinsic antipodal directions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties
open import Cubical.Data.FinSet.Constructors
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (Dec)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Truncation using (∣_∣ₕ)
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.ColoredCaps as Caps
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FiniteCoordinates as FC
import SyntheticGeometry.Octahedral.NumericPresentation as N
import SyntheticGeometry.Octahedral.ChamberDual as D
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Orbits as O
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as A
import SyntheticGeometry.BS3.AxisFrames as Frames
import SyntheticGeometry.BS3.Octahedral.VertexAntipode as Opposite
import SyntheticGeometry.BS3.Octahedral.StarTable as Table
import SyntheticGeometry.BS3.Octahedral.StarCharts as Charts
open import SyntheticGeometry.BS3.Octahedral.RotationDegreeCoordinates using (Presentation; number-path)
open import SyntheticGeometry.BS3.Octahedral.FiniteFlagOrbits using (finite-recursive)
import SyntheticGeometry.VertexLinks as K

private
  variable ℓ : Level

presentation-chart : (T : C.Base) → PT.∥ N.presentation ≡ Presentation T ∥₁
presentation-chart T = PT.map (λ p → number-path ∙ cong Presentation p) (C.T.path-from-origin T)

from-table : (T : C.Base) (Q : P.Presentation ℓ-zero → Type ℓ)
  → isProp (Q (Presentation T)) → Q N.presentation → Q (Presentation T)
from-table T Q prop table = PT.rec prop (λ p → subst Q p table) (presentation-chart T)

abstract
  simple : (T : C.Base) → K.simple (Presentation T)
  simple T = from-table T K.simple (isPropΠ2 λ _ _ → isPropIsProp) Table.graph-simple

  loopless : (T : C.Base) → K.loopless (Presentation T)
  loopless T = from-table T K.loopless (isPropΠ2 λ _ _ → Empty.isProp⊥) Table.graph-loopless

  stars : (T : C.Base) (v : P.Presentation.Vertex (Presentation T)) → K.Star (Presentation T) v
  stars T = from-table T (λ F → (v : P.Presentation.Vertex F) → K.Star F v)
    (isPropΠ (K.Star-prop (Presentation T))) Charts.all-stars

  vertices-finite : (T : C.Base) → isFinSet (P.Presentation.Vertex (Presentation T))
  vertices-finite T = from-table T (λ F → isFinSet (P.Presentation.Vertex F))
    isPropIsFinSet Table.vertices-finite

  edges-finite : (T : C.Base) → isFinSet (P.Presentation.Edge (Presentation T))
  edges-finite T = from-table T (λ F → isFinSet (P.Presentation.Edge F))
    isPropIsFinSet (EquivPresIsFinSet (invEquiv D.edge-equiv) (finite-recursive 72))

set-vertices : (T : C.Base) → isSet (P.Presentation.Vertex (Presentation T))
set-vertices T = isFinSet→isSet (vertices-finite T)

incident-decision : (T : C.Base) (v w : P.Presentation.Vertex (Presentation T))
  → Dec (K.incident (Presentation T) v w)
incident-decision T v w = isFinProp→Dec
  (isFinSetFiber (_ , isFinSet× (_ , edges-finite T) (Bool , isFinSetBool))
    (_ , isFinSet× (_ , vertices-finite T) (_ , vertices-finite T))
    (K.ends (Presentation T)) (v , w)) (simple T v w)

module Labels (T : C.Base) (v : P.Presentation.Vertex (Presentation T)) =
  K.Classify (Presentation T) v (isFinSet→Discrete (vertices-finite T))
    (incident-decision T v) (loopless T) using (label; code)

label : (T : C.Base) → P.Presentation.Vertex (Presentation T)
  → P.Presentation.Vertex (Presentation T) → Caps.cap_label Bool
label = Labels.label
code : (T : C.Base) (v : P.Presentation.Vertex (Presentation T)) → K.coding (Presentation T) v (label T v)
code = Labels.code

certificate : (T : C.Base) (v : P.Presentation.Vertex (Presentation T))
  → K.star-data (Presentation T) (set-vertices T) (label T v)
certificate T v = K.star-certificate (set-vertices T) (stars T v) (label T v) (code T v)

module At (T : C.Base) (v : P.Presentation.Vertex (Presentation T)) =
  K.Direction (Presentation T) (set-vertices T) v (label T v) (code T v) (certificate T v)
    using (Link; direction)

Link : (T : C.Base) → P.Presentation.Vertex (Presentation T) → Type₀
Link = At.Link

axes-inhabited : (T : C.Base) → PT.∥ C.Axes T ∥₁
axes-inhabited T = PT.map (λ e → invEq (compEquiv e C.axis-flags-equiv) S.x₀) (C.axes-locally T)

others-exist : (T : C.Base) (i : C.Axes T) → PT.∥ S.OtherAxis (C.Axes T) i ∥₁
others-exist T i = PT.map (λ e → choose (compEquiv e C.axis-flags-equiv)) (C.axes-locally T)
  where
  choose : C.Axes T ≃ S.Axis → S.OtherAxis (C.Axes T) i
  choose e = invEq e (k .fst) , λ p → k .snd (sym (secEq e (k .fst)) ∙ cong (e .fst) p)
    where k = FC.other (e .fst i) false

module Antipode (T : C.Base) = Opposite.Signed (C.Axes T) (C.Signs T) (C.signs-locally T)
  using (opposite; opposite-distinct; opposite-nonincident)

abstract
  direction : (T : C.Base) (v : P.Presentation.Vertex (Presentation T))
    → Link T v ≃ Frames.Intrinsic.Direction (A.reflection T .fst) (P.realization-vertex v)
  direction T v = compEquiv
    (At.direction T v (Antipode.opposite T v)
      (Antipode.opposite-distinct T (O.axes-set T) (axes-inhabited T) (others-exist T) v)
      (Antipode.opposite-nonincident T v))
    (compPathrEquiv (sym (cong ∣_∣ₕ
      (A.Signed.antipode-vertex (C.Axes T) (C.Signs T) (C.signs-locally T) v))))
