{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.LowerOrbit.RealizeLoopTransfer where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (PathP≡doubleCompPathˡ)
open import Cubical.Algebra.Group.Base using (Group; makeGroup)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Cubical.HITs.EilenbergMacLane1 as E₁
import SyntheticGeometry.Cellular.EMRecognition as R

private
  variable
    ℓX ℓY : Level

loop-group : (X : Pointed ℓX) → isGroupoid (typ X) → Group ℓX
loop-group X groupoid = makeGroup refl _∙_ sym
  (groupoid (pt X) (pt X)) assoc
  (λ p → sym (rUnit p)) (λ p → sym (lUnit p)) rCancel lCancel

-- A multiplicative map on the literal loops of a connected groupoid
-- is realized by a pointed map. The output calibration retains its
-- actual change-of-basepoint path.
module Transfer (X : Pointed ℓX) (Y : Pointed ℓY)
  (connected : isConnected 2 (typ X))
  (groupoidX : isGroupoid (typ X)) (groupoidY : isGroupoid (typ Y))
  (u : typ (Ω X) → typ (Ω Y))
  (multiply : (p q : typ (Ω X)) → u (p ∙ q) ≡ u p ∙ u q) where

  G : Group ℓX
  G = loop-group X groupoidX

  module Model = R.GroupoidModel G X connected groupoidX
    (idEquiv _) (λ p q → refl)

  recursor : E₁.EM₁ G → typ Y
  recursor = E₁.rec' G groupoidY (pt Y) u multiply

  realized : typ X → typ Y
  realized x = recursor (invEq (fst Model.equivalence) x)

  beta : (a : E₁.EM₁ G) → realized (Model.classify a) ≡ recursor a
  beta a = cong recursor (retEq (fst Model.equivalence) a)

  at-point : realized (pt X) ≡ pt Y
  at-point = beta E₁.embase

  pointed : X →∙ Y
  pointed = realized , at-point

  on-loops : (p : typ (Ω X)) → fst (Ω→ pointed) p ≡ u p
  on-loops p = transport
    (PathP≡doubleCompPathˡ at-point
      (cong (λ a → realized (Model.classify a)) (E₁.emloop p))
      (cong recursor (E₁.emloop p)) at-point)
    (λ j i → beta (E₁.emloop p i) j)
