{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.FiniteEdgeOrbits where

-- Every actual flag edge carries two distinct signed corners.  For a
-- face edge the second axis comes from the constructed square outgoing
-- map, so it is defined uniformly on the torsor family.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties
open import Cubical.Relation.Nullary using (¬_; isProp¬)
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Octahedral.ChamberDual as D
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.PolygonTurns as Turns
import SyntheticGeometry.BS3.Octahedral.AxisPolygonOrientation as Square
import SyntheticGeometry.FiniteOrbits as Finite
open import SyntheticGeometry.BS3.Octahedral.RotationDegreeCoordinates
open import SyntheticGeometry.BS3.Octahedral.FiniteFlagOrbits

Sides : C.Base → Type₀
Sides T = P.Presentation.Edge (Presentation T)

record TwoCorners (T : C.Base) : Type₀ where
  field
    first-axis second-axis : C.Axes T
    apart : ¬ (first-axis ≡ second-axis)
    first-sign : C.Signs T first-axis
    second-sign : C.Signs T second-axis
open TwoCorners

face-corners : (T : C.Base) → ((i : C.Axes T) → C.Signs T i) → C.Axes T → TwoCorners T
face-corners T f i = record
  { first-axis = i ; second-axis = j .fst ; apart = λ p → j .snd (sym p)
  ; first-sign = f i ; second-sign = f (j .fst) }
  where
  j = Square.Marked.square-outgoing T i (f i) .fst (inr (λ j → f (j .fst))) .snd

select : (T : C.Base) → Sides T → TwoCorners T
select T (inl ((m , u) , j)) = record
  { first-axis = j .fst ; second-axis = k .fst
  ; apart = λ p → Turns.Marked.complement-apart T m j (Σ≡Prop (λ _ → isProp¬ _) (sym p))
  ; first-sign = u j ; second-sign = u k }
  where k = Turns.Marked.complement T m j
select T (inr (inl (f , i))) = face-corners T f i
select T (inr (inr (f , i))) = face-corners T f i

first second : (T : C.Base) → Sides T → C.Vertices T
first T e = first-sign (select T e) .fst
second T e = second-sign (select T e) .fst

edge-distinct : (e : Sides C.origin)
  → ¬ (C.vertices-at-origin .fst (first C.origin e) .fst
    ≡ C.vertices-at-origin .fst (second C.origin e) .fst)
edge-distinct e p = apart s (invEq (congEquiv C.axes-at-origin)
  (sym (axis-of (first-axis s) (first-sign s)) ∙ p ∙ axis-of (second-axis s) (second-sign s)))
  where s = select C.origin e

edges-at-origin-finite : isFinSet (Sides C.origin)
edges-at-origin-finite = EquivPresIsFinSet (pathToEquiv (cong P.Presentation.Edge number-path))
  (EquivPresIsFinSet (invEquiv D.edge-equiv) (finite-recursive 72))

finite-edge-orbits : isFinSet (Σ C.Base Sides)
finite-edge-orbits = Finite.Free.finite-orbit C.origin C.base-connected loops-finite
  Sides edges-at-origin-finite (pair-stabilizer Sides first second edge-distinct)
