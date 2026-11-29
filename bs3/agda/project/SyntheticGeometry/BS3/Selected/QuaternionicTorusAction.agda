{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.QuaternionicTorusAction where

-- The selected CD product acts on every joined path-phase fiber.
-- Collecting those fibers gives the actual Hopf base, with the original
-- product/projection calibration on its distinguished fiber.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.Join as J
open import SyntheticGeometry.BS3.Selected.HopfStage
import SyntheticGeometry.BS3.Selected.QuaternionicTorsor as Torsor
import SyntheticGeometry.BS3.Selected.TorusHopfCoordinates as Phase
import SyntheticGeometry.BS3.Selected.SuspendedComplexHopf as Hopf
import SyntheticGeometry.BS3.Selected.ProjectiveDescent as Descent

open Phase using (K; K∙; point; Fiber; phase-coordinate) public
private
  frame : S₊ 3 → QuaternionicSpace
  frame = invEq (join-circles-sphere3 .fst)

coordinate : S₊ 3 → Fiber point
coordinate x = J.join→ (phase-coordinate .fst .fst) (phase-coordinate .fst .fst) (frame x)

left-action : S₊ 3 → (z : K) → Fiber z → Fiber z
left-action a z = Torsor.PathTorsor.coherent K∙ phase-coordinate z (frame a)

action-at : (a x : S₊ 3)
  → left-action a point (coordinate x) ≡ coordinate (sphere3-multiply a x)
action-at a x = Torsor.PathTorsor.at-origin K∙ phase-coordinate (frame a) (frame x)
  ∙ cong (J.join→ (phase-coordinate .fst .fst) (phase-coordinate .fst .fst))
    (sym (retEq (join-circles-sphere3 .fst) (quaternionic-multiply (frame a) (frame x))))

surface : Σ K Fiber ≃ S₊ 2
surface = compEquiv Phase.surface (Hopf.base-coordinate .fst)

projection-at : (x : S₊ 3) → surface .fst (point , coordinate x) ≡ Hopf.sphere-eta .fst x
projection-at x = cong (Hopf.base-coordinate .fst .fst) (Phase.projection-at x)

private
  on-total : S₊ 3 → Σ K Fiber → Σ K Fiber
  on-total a (z , u) = z , left-action a z u

sphere-action : S₊ 3 → S₊ 2 → S₊ 2
sphere-action a s = surface .fst (on-total a (invEq surface s))
sphere-action-beta : (a x : S₊ 3)
  → sphere-action a (Hopf.sphere-eta .fst x) ≡ Hopf.sphere-eta .fst (sphere3-multiply a x)
sphere-action-beta a x = cong (surface .fst ∘ on-total a)
    (cong (invEq surface) (sym (projection-at x)) ∙ retEq surface (point , coordinate x))
  ∙ cong (λ z → surface .fst (point , z)) (action-at a x)
  ∙ projection-at (sphere3-multiply a x)
