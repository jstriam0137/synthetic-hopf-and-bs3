{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.CarrierColumns where

-- The signed outer columns are filled in one actual contractible cone.
-- Their complete equatorial columns are the unchanged given circle
-- homotopy, mapped through the literal equatorial inclusion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt; isContrUnit)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.TransverseConeChart as Chart

private variable ℓ : Level

module Draw (A : Type ℓ) (f : A → A)
  (h : (q : J.join A A) → J.join→ f f q ≡ q) where
  Q = J.join A A
  K = J.join A Unit
  Carrier = J.join Q Unit
  module Cone = Chart.Chart A A Unit using (write)

  core : Q → Carrier
  core = J.inl
  mirror : K → K
  mirror = J.join→ f (λ x → x)

  local-edge : (a : A) (q : K) → core (J.inl a) ≡ Cone.write (J.inr q)
  local-edge a q = cong Cone.write (J.push a q)

  circle-shape : A → O.Shape A Q
  circle-shape b .O.Shape.x₀ a = J.inl (f a)
  circle-shape b .O.Shape.x₁ a = J.inl a
  circle-shape b .O.Shape.y = J.inr (f b)
  circle-shape b .O.Shape.z = J.inr b
  circle-shape b .O.Shape.left a = h (J.inl a)
  circle-shape b .O.Shape.incoming a = J.push (f a) (f b)
  circle-shape b .O.Shape.outgoing a = J.push a b

  circle-column : (b : A) → O.Column (circle-shape b)
  circle-column b .fst = h (J.inr b)
  circle-column b .snd a i j = h (J.push a b i) j

  shape : K → O.Shape A Carrier
  shape q .O.Shape.x₀ a = core (J.inl (f a))
  shape q .O.Shape.x₁ a = core (J.inl a)
  shape q .O.Shape.y = Cone.write (J.inr (mirror q))
  shape q .O.Shape.z = Cone.write (J.inr q)
  shape q .O.Shape.left a = cong core (h (J.inl a))
  shape q .O.Shape.incoming a = local-edge (f a) (mirror q)
  shape q .O.Shape.outgoing a = local-edge a q

  carrier-contractible : isContr Carrier
  carrier-contractible = J.isContrJoinR isContrUnit

  column-contractible : (q : K) → isContr (O.Column (shape q))
  column-contractible q = O.contractible carrier-contractible (shape q)

  equatorial : (b : A) → O.Column (shape (J.inl b))
  equatorial b = O.map-column core (circle-column b)

  drawing : (q : K) → O.Column (shape q)
  drawing (J.inl b) = equatorial b
  drawing (J.inr tt) = column-contractible (J.inr tt) .fst
  drawing (J.push b tt i) = isProp→PathP
    (λ i → isContr→isProp (column-contractible (J.push b tt i)))
    (equatorial b) (column-contractible (J.inr tt) .fst) i

  drawing-equator : (b : A) → drawing (J.inl b) ≡ O.map-column core (circle-column b)
  drawing-equator b = refl

  -- This is a complete equality of columns, not only their vertex path.
  unique : (d : (q : K) → O.Column (shape q)) → drawing ≡ d
  unique d = funExt λ q → isContr→isProp (column-contractible q) (drawing q) (d q)
