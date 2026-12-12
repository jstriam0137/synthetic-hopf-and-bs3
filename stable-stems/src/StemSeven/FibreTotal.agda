{-# OPTIONS --safe --cubical --guardedness #-}
module StemSeven.FibreTotal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)

-- The total space of the actual homotopy fibres is canonically the
-- domain.  With this equivalence the induced projection computes to f.
module Fibres (f : S₊∙ 15 →∙ S₊∙ 8) where
  D = fiber (fst f)

  private
    totalIso : Iso (Σ (S₊ 8) D) (S₊ 15)
    Iso.fun totalIso (_ , x , _) = x
    Iso.inv totalIso x = fst f x , x , refl
    Iso.sec totalIso x = refl
    Iso.ret totalIso (b , x , p) i = p i , x , λ j → p (i ∧ j)

  total : Σ (S₊ 8) D ≃ S₊ 15
  total = isoToEquiv totalIso
