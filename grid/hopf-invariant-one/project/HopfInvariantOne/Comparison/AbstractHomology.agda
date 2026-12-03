{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Comparison.AbstractHomology where

-- An opaque presentation of the already constructed quotient.  This
-- keeps normalization of large page records from unfolding the entire
-- quotient group structure while checking later page equivalences.
-- actual-homology identifies it with the literal kernel/image quotient.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Comparison.HomologyDescent as D

abstract
  Homology : {ℓ : Level} → H.ShortComplex ℓ → AbGroup ℓ
  Homology = H.Construction.Homology

  actual-homology : {ℓ : Level} (C : H.ShortComplex ℓ)
    → AbGroupEquiv (H.Construction.Homology C) (Homology C)
  actual-homology C = idGroupEquiv

  onHomologyHom : {ℓ : Level} {S T : H.ShortComplex ℓ}
    → H.ChainMap S T → AbGroupHom (Homology S) (Homology T)
  onHomologyHom {S = S} {T = T} f = H.Induced.onHomologyHom {source = S} {target = T} f

  actual-map : {ℓ : Level} {S T : H.ShortComplex ℓ} (f : H.ChainMap S T)
    (x : H.Construction.Homology S .fst)
    → onHomologyHom f .fst (actual-homology S .fst .fst x)
      ≡ actual-homology T .fst .fst (H.Induced.onHomology {source = S} {target = T} f x)
  actual-map f x = refl

  homology-injective : {ℓ : Level} {S T : H.ShortComplex ℓ} (f : H.ChainMap S T)
    → isInjective (H.ChainMap.onMiddle f) → isSurjective (H.ChainMap.onIncoming f)
    → isInjective (onHomologyHom f)
  homology-injective {S = S} {T = T} f = H.Induced.homology-injective {source = S} {target = T} f

  homology-surjective : {ℓ : Level} {S T : H.ShortComplex ℓ} (f : H.ChainMap S T)
    → isSurjective (H.ChainMap.onMiddle f) → isInjective (H.ChainMap.onOutgoing f)
    → isSurjective (onHomologyHom f)
  homology-surjective {S = S} {T = T} f = H.Induced.homology-surjective {source = S} {target = T} f

  cycles-surjective : {ℓ : Level} {S T : H.ShortComplex ℓ} (f : H.ChainMap S T)
    → isSurjective (H.ChainMap.onIncoming f)
    → isSurjective (onHomologyHom f)
    → isSurjective (H.Induced.onCyclesHom {source = S} {target = T} f)
  cycles-surjective {S = S} {T = T} f = D.Construction.cycles-surjective {source = S} {target = T} f

  middle-surjective : {ℓ : Level} {S T : H.ShortComplex ℓ} (f : H.ChainMap S T)
    → ((y : H.ShortComplex.Middle T .fst)
        → H.ShortComplex.outgoing T .fst y ≡ AbGroupStr.0g (H.ShortComplex.Outgoing T .snd))
    → isSurjective (H.ChainMap.onIncoming f)
    → isSurjective (onHomologyHom f)
    → isSurjective (H.ChainMap.onMiddle f)
  middle-surjective {S = S} {T = T} f = D.Construction.middle-surjective {source = S} {target = T} f

  middle-injective : {ℓ : Level} {S T : H.ShortComplex ℓ} (f : H.ChainMap S T)
    → ((x : H.ShortComplex.Middle S .fst)
        → H.ShortComplex.outgoing S .fst x ≡ AbGroupStr.0g (H.ShortComplex.Outgoing S .snd))
    → isInjective (D.Construction.IncomingSquare.image-hom {source = S} {target = T} f)
    → isInjective (onHomologyHom f)
    → isInjective (H.ChainMap.onMiddle f)
  middle-injective {S = S} {T = T} f = D.Construction.middle-injective {source = S} {target = T} f
