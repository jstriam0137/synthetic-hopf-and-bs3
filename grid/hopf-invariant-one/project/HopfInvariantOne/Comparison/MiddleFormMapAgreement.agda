{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Comparison.MiddleFormMapAgreement where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡)
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.Homology as H

module At {ℓ : Level} {C D : H.ShortComplex ℓ} (u v : H.ChainMap C D) where
  private
    module S = H.Construction C
    module T = H.Construction D
    module U = H.Induced u
    module V = H.Induced v
  abstract
    agree : ((x : S.Cycles .fst) → H.ChainMap.onMiddle u .fst (x .fst) ≡ H.ChainMap.onMiddle v .fst (x .fst)) →
      U.onHomologyHom ≡ V.onHomologyHom
    agree same = GroupHom≡ (funExt (SQ.elimProp (λ _ → T.Hg.is-set _ _)
      (λ z → cong T.class (T.cycle≡ (same z)))))
