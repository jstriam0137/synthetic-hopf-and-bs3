{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.DerivedStableHomology where

-- The kernel-boundary presentation used for derivation is ordinary
-- homology at every positive representative with a preceding layer.
-- Surjectivity of that preceding layer onto ker(i) is proved exactness,
-- and only its merely inhabited fibers are used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Comparison.AbstractHomology as AH
import HopfInvariantOne.Serre.HomologyEquivalence as HE
open import HopfInvariantOne.Serre.StableExactCouple using (Couple; advance)
import HopfInvariantOne.Serre.StableExactCouple as Stable
import HopfInvariantOne.Serre.DerivedStableTriangle as Triangle
import HopfInvariantOne.Serre.DerivedStableExactCouple as Derived

module Comparison {r : ℕ} {ℓ : Level} (C : Couple r ℓ) (N q t : ℕ) where
  private
    module Old = Couple C
    module P = Stable.Construction C
  module T = Triangle.Construction C (suc N) (suc (r + q)) t
  module S = H.Construction (P.complex N q t)

  onto-kernel : AbGroupHom (Old.Layer N q t) T.Kernel
  onto-kernel .fst x = Old.inclusion N q t .fst x , Old.step-after-inclusion N q t x
  onto-kernel .snd = makeIsGroupHom
    (λ x y → kerGroup≡ (Old.step (suc N) (suc (r + q)) t)
      (IsGroupHom.pres· (Old.inclusion N q t .snd) x y))

  onto-kernel-surjective : isSurjective onto-kernel
  onto-kernel-surjective x = PT.map
    (λ { (e , ke=x) → e , kerGroup≡ (Old.step (suc N) (suc (r + q)) t) ke=x })
    (Old.exact-step N q t (x .fst) (x .snd))

  chain-map : H.ChainMap (P.complex N q t) T.complex
  chain-map = record
    { onIncoming = onto-kernel
    ; onMiddle = idGroupHom
    ; onOutgoing = idGroupHom
    ; incoming-square = λ _ → refl
    ; outgoing-square = λ _ → refl
    }

  abstract
    equivalence : AbGroupEquiv S.Homology T.H.Homology
    equivalence = HE.comparison {S = P.complex N q t} {T = T.complex} chain-map
      (idEquiv _ .snd) onto-kernel-surjective (λ x p → p)

module Construction {r : ℕ} {ℓ : Level} (C : Couple r ℓ) where
  module P = Stable.Construction C
  module D = Derived.Construction C

  abstract
    next-homology-equivalence : (N q t : ℕ)
      → AbGroupEquiv (AH.Homology (P.complex N q (suc t)))
        (Couple.Layer D.derived N (suc (r + q)) t)
    next-homology-equivalence N q t = compGroupEquiv
      (invGroupEquiv (AH.actual-homology (P.complex N q (suc t))))
      (compGroupEquiv (Comparison.equivalence C N q (suc t))
        (D.actual-quotient N (suc (r + q)) t))
