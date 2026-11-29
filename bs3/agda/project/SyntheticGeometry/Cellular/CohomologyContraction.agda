{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.CohomologyContraction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout.Base as P
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.Cellular.MayerVietorisNull as MV
open import SyntheticGeometry.Cellular.EMRecognition using (connected-truncated-model)

private
  variable
    ℓ ℓA ℓC ℓO ℓL ℓR : Level

ReducedClassesVanish : (ℓC : Level) (n : ℕ) (X : Pointed ℓA)
  → Type (ℓ-max ℓA (ℓ-suc ℓC))
ReducedClassesVanish ℓC n X = (G : AbGroup ℓC) (f : typ X → EM G n)
  → PT.∥ ((x : typ X) → f (pt X) ≡ f x) ∥₁

-- The coefficient group is produced from the actual next truncation.
-- It lies in X's universe, so this theorem needs no resizing principle.
cohomology-connectivity-step : (n : ℕ) (X : Pointed ℓ)
  → isConnected (3 + n) (typ X)
  → ReducedClassesVanish ℓ (2 + n) X
  → isConnected (4 + n) (typ X)
cohomology-connectivity-step n X con vanish = PT.rec isPropIsContr build (vanish G f)
  where
  Y : Pointed _
  Y = Tr.hLevelTrunc (4 + n) (typ X) , Tr.∣ pt X ∣
  conY : isConnected (3 + n) (typ Y)
  conY = isOfHLevelRespectEquiv 0 (isoToEquiv (Tr.truncOfTruncIso (3 + n) 1)) con
  model : Σ[ G ∈ AbGroup _ ] (EM∙ G (2 + n) ≃∙ Y)
  model = connected-truncated-model n Y conY (Tr.isOfHLevelTrunc (4 + n))
  G = fst model
  e = fst (snd model)
  f : typ X → EM G (2 + n)
  f x = invEq e Tr.∣ x ∣
  build : ((x : typ X) → f (pt X) ≡ f x) → isContr (typ Y)
  build h = pt Y , Tr.elim
    (λ y → isOfHLevelPath (4 + n) (Tr.isOfHLevelTrunc (4 + n)) (pt Y) y)
    (λ x → sym (secEq e Tr.∣ pt X ∣) ∙ cong (fst e) (h x) ∙ secEq e Tr.∣ x ∣)

cohomology-five-connected : (X : Pointed ℓ)
  → isConnected 3 (typ X)
  → ReducedClassesVanish ℓ 2 X → ReducedClassesVanish ℓ 3 X
  → ReducedClassesVanish ℓ 4 X → ReducedClassesVanish ℓ 5 X
  → isConnected 7 (typ X)
cohomology-five-connected X con v₂ v₃ v₄ v₅ =
  cohomology-connectivity-step 3 X
    (cohomology-connectivity-step 2 X
      (cohomology-connectivity-step 1 X
        (cohomology-connectivity-step 0 X con v₂) v₃) v₄) v₅

finite-cohomology-contraction : (X : Pointed ℓ)
  → D.Dimension ℓ 5 (typ X) → isConnected 3 (typ X)
  → ReducedClassesVanish ℓ 2 X → ReducedClassesVanish ℓ 3 X
  → ReducedClassesVanish ℓ 4 X → ReducedClassesVanish ℓ 5 X
  → isContr (typ X)
finite-cohomology-contraction X dim con v₂ v₃ v₄ v₅ =
  D.contract-from-dimension 5 (pt X) dim
    (cohomology-five-connected X con v₂ v₃ v₄ v₅)

module PushoutTests {O : Type ℓO} {L : Type ℓL} {R : Type ℓR}
  (l : O → L) (r : O → R) (a : O) where
  space : Pointed (ℓ-max ℓO (ℓ-max ℓL ℓR))
  space = P.Pushout l r , P.inl (l a)

  Test : (ℓC : Level) (n : ℕ) → Type (ℓ-max (ℓ-suc ℓC) (ℓ-max ℓO (ℓ-max ℓL ℓR)))
  Test ℓC n = (G : AbGroup ℓC)
    → MV.Tests.NullRestrictions l r a (EM G n)
      × MV.Tests.LoopRestrictionsSurject l r a (EM G n)

  vanishing-on-pushout : (n : ℕ) → Test ℓC n → ReducedClassesVanish ℓC n space
  vanishing-on-pushout n tests G = MV.Tests.mayer-vietoris-null l r a (EM G n)
    (fst (tests G)) (snd (tests G))

-- Explicit small representative: the dimension hypothesis and all
-- coefficient groups are required only in the universe of S. The
-- equivalence S ≃ X is supplied as concrete data, never as resizing.
module SmallRepresentative (X : Pointed ℓA) (S : Type ℓ) (e : S ≃ typ X) where
  small-space : Pointed ℓ
  small-space = S , invEq e (pt X)

  vanishing : (n : ℕ) → ReducedClassesVanish ℓ n X
    → ReducedClassesVanish ℓ n small-space
  vanishing n v G f = PT.map
    (λ h s → h (fst e s) ∙ cong f (retEq e s))
    (v G (λ x → f (invEq e x)))

  contraction : D.Dimension ℓ 5 (typ X) → isConnected 3 (typ X)
    → ReducedClassesVanish ℓ 2 X → ReducedClassesVanish ℓ 3 X
    → ReducedClassesVanish ℓ 4 X → ReducedClassesVanish ℓ 5 X
    → isContr (typ X)
  contraction dim con v₂ v₃ v₄ v₅ = isOfHLevelRespectEquiv 0 e
    (finite-cohomology-contraction small-space (D.along-equiv (invEquiv e) dim)
      (isConnectedRetractFromIso 3 (equivToIso e) con)
      (vanishing 2 v₂) (vanishing 3 v₃) (vanishing 4 v₄) (vanishing 5 v₅))
