{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.HomologyEquivalence where

-- The proved local comparison theorem, kept opaque before substituting
-- large exact-couple quotient constructions into it.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Comparison.AbstractHomology as AH

abstract
  comparison : {ℓ : Level} {S T : H.ShortComplex ℓ} (f : H.ChainMap S T)
    → isEquiv (H.ChainMap.onMiddle f .fst)
    → isSurjective (H.ChainMap.onIncoming f)
    → isInjective (H.ChainMap.onOutgoing f)
    → AbGroupEquiv (H.Construction.Homology S) (H.Construction.Homology T)
  comparison {S = S} {T = T} f =
    H.Induced.homology-equivalence-from-middle-equiv {source = S} {target = T} f

  opaque-comparison : {ℓ : Level} {S T : H.ShortComplex ℓ} (f : H.ChainMap S T)
    → isEquiv (H.ChainMap.onMiddle f .fst)
    → isSurjective (H.ChainMap.onIncoming f)
    → isInjective (H.ChainMap.onOutgoing f)
    → AbGroupEquiv (AH.Homology S) (AH.Homology T)
  opaque-comparison {S = S} {T = T} f middle incoming outgoing =
    compGroupEquiv (invGroupEquiv (AH.actual-homology S))
      (compGroupEquiv (comparison {S = S} {T = T} f middle incoming outgoing)
        (AH.actual-homology T))

  middle-contractible : {ℓ : Level} (C : H.ShortComplex ℓ)
    → isContr (H.ShortComplex.Middle C .fst) → isContr (H.Construction.Homology C .fst)
  middle-contractible C contr = Q.Hg.0g ,
    SQ.elimProp (λ _ → Q.Hg.is-set _ _)
      (λ x → cong Q.class (Q.cycle≡
        (sym (contr .snd (AbGroupStr.0g (H.ShortComplex.Middle C .snd)))
          ∙ contr .snd (x .fst))))
    where module Q = H.Construction C
