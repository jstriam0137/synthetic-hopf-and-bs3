{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.DirectSumEmptyPoint where

-- The two extreme supports in a sparse tridegree: no index, or one
-- canonical index. Both maps and the surviving basis vector are explicit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.DirectSumSelection as D

module Construction (I : Type₀) (G : AbGroup ℓ-zero) where
  private module S = D.Construction I (λ _ → G)
  empty-support : (I → ⊥) → isContr (S.Total .fst)
  empty-support no-index = AbGroupStr.0g (S.Total .snd) ,
    S.hom-agreement S.Total trivGroupHom idGroupHom (λ i _ → Empty.rec (no-index i))

  sum : AbGroupHom S.Total G
  sum = UP.⊕HIT→H-hom I S.Carrier S.structure G (λ _ → idGroupHom)

  module Point (c : isContr I) where
    basis : AbGroupHom G S.Total
    basis = S.basis (c .fst)
    restores : (x : S.Total .fst) → basis .fst (sum .fst x) ≡ x
    restores = S.hom-agreement S.Total (compGroupHom sum basis) idGroupHom
      (λ i b → cong (λ j → S.basis j .fst b) (c .snd i))
    equiv : AbGroupEquiv G S.Total
    equiv .fst = isoToEquiv (iso (basis .fst) (sum .fst) restores (λ x → refl))
    equiv .snd = basis .snd
