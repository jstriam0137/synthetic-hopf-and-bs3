{-# OPTIONS --safe --cubical #-}
module Hopf.Homotopy.NormalizedHopf where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Susp.Base using (north; south)
import Hopf.Homotopy.HSpaceNormalization as Normalize
import Hopf.Homotopy.SphericalTranslationHopf as Hopf

module Construction (n : ℕ) (A : Pointed₀) (raw : typ A → typ A → typ A)
  (left : (x : typ A) → isEquiv (raw x))
  (right : (x : typ A) → isEquiv (λ y → raw y x))
  (sphere : typ A ≃ S₊ n) where
  module N = Normalize.FromTranslations A raw (left (pt A)) (right (pt A))
  open N public using (multiply; hspace; normalizedMultiplicationFormula; leftUnit; corner)

  normalizedLeft : (x : typ A) → isEquiv (multiply x)
  normalizedLeft x = snd (compEquiv (raw z , left z) (invEquiv N.L))
    where z = invEq N.R (equivFun N.L x)
  normalizedRight : (y : typ A) → isEquiv (λ x → multiply x y)
  normalizedRight y = snd (compEquiv N.L (compEquiv (invEquiv N.R)
    (compEquiv ((λ z → raw z y) , right y) (invEquiv N.L))))

  module F = Hopf.Construction n A multiply normalizedLeft normalizedRight sphere
  open F public using (family; totalEquiv; projection; projectionTotal; fiberChart; familyMerely; fibersMerely)

  northChart : family (equivFun F.baseEquiv north) ≃ S₊ n
  northChart = compEquiv (pathToEquiv (cong F.H.family (retEq F.baseEquiv north))) sphere
  southChart : family (equivFun F.baseEquiv south) ≃ S₊ n
  southChart = compEquiv (pathToEquiv (cong F.H.family (retEq F.baseEquiv south))) sphere
