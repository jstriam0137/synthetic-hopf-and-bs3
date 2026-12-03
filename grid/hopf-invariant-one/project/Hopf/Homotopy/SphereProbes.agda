{-# OPTIONS --safe --cubical #-}
module Hopf.Homotopy.SphereProbes where

-- A closed test target for every sphere dimension.  The finite-carrier
-- construction can use this single API without assuming a sphere H-space.
-- The two low dimensions use their elementary self-probes.  For every
-- dimension >= 2 the target is a loop space, and Freudenthal detects maps.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
import Cubical.Data.Nat.Order as N
open import Cubical.Data.Bool using (Bool; isSetBool)
open import Cubical.Data.Unit using (Unit; tt; isContrUnit)
open import Cubical.Data.Int using (ℤ)
open import Cubical.HITs.S1 using (S¹; Iso-basedΩS¹-ℤ)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (Susp; north; toSusp)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Hopf.Homotopy.SphereFunctionTest using
  (connectedSpherePost; detectsByConnectedPost)
open import Hopf.Homotopy.RetractHomotopyNormalization using
  (UniformLoops; loopsOfPathType; loopsOfFunctionSpace)

-- An equivalence on all endomaps detects the map used for precomposition.
-- Both inverse laws are proved; a merely split injection is not enough.
selfProbeDetects : {ℓ : Level} {A : Type ℓ} (u : A → A)
  → isEquiv (λ (f : A → A) → f ∘ u) → isEquiv u
selfProbeDetects {A = A} u test = isoToIsEquiv
  (iso u v (funExt⁻ right) (funExt⁻ left))
  where
  E : (A → A) ≃ (A → A)
  E = (λ f → f ∘ u) , test
  v : A → A
  v = invEq E (idfun A)
  left : v ∘ u ≡ idfun A
  left = secEq E (idfun A)
  right : u ∘ v ≡ idfun A
  right = sym (retEq E (u ∘ v))
    ∙ cong (invEq E) (cong (λ g → u ∘ g) left)
    ∙ retEq E (idfun A)

Probe : ℕ → Type₀
Probe zero = Bool
Probe (suc zero) = S¹
Probe (suc (suc n)) = Path (Susp (S₊ (suc (suc n)))) north north

ProbeLoops : ℕ → Type₀
ProbeLoops zero = Unit
ProbeLoops (suc zero) = ℤ
ProbeLoops (suc (suc n)) = Path (Probe (suc (suc n))) refl refl

probeUniformLoops : (n : ℕ) → UniformLoops (Probe n) (ProbeLoops n)
probeUniformLoops zero x = isContr→Equiv
  (refl , λ p → isSetBool x x refl p) isContrUnit
probeUniformLoops (suc zero) x = isoToEquiv (Iso-basedΩS¹-ℤ x)
probeUniformLoops (suc (suc n)) = loopsOfPathType
  (Susp (S₊ (suc (suc n)))) refl

probeFunctionLoops : (n : ℕ) (A : Type₀)
  → UniformLoops (A → Probe n) (A → ProbeLoops n)
probeFunctionLoops n A = loopsOfFunctionSpace A (probeUniformLoops n)

module Higher (n : ℕ) where
  dimension = suc (suc n)
  unit : S₊ dimension → Probe dimension
  unit = toSusp (S₊∙ dimension)

  -- 2 + dimension <= dimension + dimension.  This is the exact
  -- connectivity needed for sections over the dimension-sphere.
  enoughConnectivity : suc (suc dimension) N.≤ dimension + dimension
  enoughConnectivity = N.≤-+ʳ {k = dimension}
    (N.suc-≤-suc (N.suc-≤-suc N.zero-≤))

  unitConnected : isConnectedFun (suc (suc dimension)) unit
  unitConnected = isConnectedFun≤ (suc (suc dimension))
    (dimension + dimension) unit enoughConnectivity
    (isConnectedσ (suc n) (sphereConnected dimension))

  postConnected : isConnectedFun 2
    (λ (f : S₊ dimension → S₊ dimension) → unit ∘ f)
  postConnected = connectedSpherePost dimension unit unitConnected

  detects : (u : S₊ dimension → S₊ dimension)
    → isEquiv (λ (f : S₊ dimension → Probe dimension) → f ∘ u)
    → isEquiv u
  detects = detectsByConnectedPost unit postConnected

probeDetects : (n : ℕ) (u : S₊ n → S₊ n)
  → isEquiv (λ (f : S₊ n → Probe n) → f ∘ u) → isEquiv u
probeDetects zero = selfProbeDetects
probeDetects (suc zero) = selfProbeDetects
probeDetects (suc (suc n)) = Higher.detects n
