{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.FiniteCochainCycleComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.Homology as H

-- A change of representatives by a genuine coboundary, together with
-- reflection of primitives, gives a quotient equivalence without a
-- degreewise surjectivity assumption on the inclusion of cochains.
module At {ℓ : Level} {C D : H.ShortComplex ℓ} (f : H.ChainMap C D) where
  module S = H.ShortComplex C
  module T = H.ShortComplex D
  module P = H.Construction C
  module Q = H.Construction D
  module M = H.Induced f
  module F = H.ChainMap f
  open AbGroupStr (T.Middle .snd) using (_+_)
  Covers = (y : Q.Cycles .fst) → Σ[ x ∈ P.Cycles .fst ] Σ[ h ∈ T.Incoming .fst ]
    (T.incoming .fst h + F.onMiddle .fst (x .fst)) ≡ y .fst
  Reflects = (x : P.Cycles .fst) (h : T.Incoming .fst) → T.incoming .fst h ≡ F.onMiddle .fst (x .fst)
    → Σ[ a ∈ S.Incoming .fst ] S.incoming .fst a ≡ x .fst

  module Proven (covers : Covers) (reflects : Reflects) where
    private
      surj : isSurjective M.onHomologyHom
      surj = SQ.elimProp (λ _ → PT.squash₁) λ y → PT.∣ P.class (covers y .fst) , correct y ∣₁
        where
        correct : ∀ y → Q.class (M.onCycles (covers y .fst)) ≡ Q.class y
        correct y = sym (Q.Hg.+IdL _)
          ∙ cong (λ u → u Q.Hg.+ Q.class (M.onCycles x)) (sym zero)
          ∙ sym (IsGroupHom.pres· (Q.classHom .snd) (Q.boundaryHom .fst h) (M.onCycles x))
          ∙ cong Q.class (Q.cycle≡ (covers y .snd .snd))
          where
          x = covers y .fst
          h = covers y .snd .fst
          zero = Q.image→class-zero (Q.boundaryHom .fst h) PT.∣ h , refl ∣₁
      inj : isInjective M.onHomologyHom
      inj = SQ.elimProp (λ _ → isPropΠ (λ _ → P.Hg.is-set _ _)) λ x eq →
        P.image→class-zero x (PT.map (λ z → let a = reflects x (z .fst) (cong fst (z .snd))
                                             in a .fst , P.cycle≡ (a .snd)) (Q.class-zero→image (M.onCycles x) eq))
    equivalence : AbGroupEquiv P.Homology Q.Homology
    equivalence = BijectionIsoToGroupEquiv (bijIso M.onHomologyHom inj surj)
    on-class : ∀ z → equivalence .fst .fst (P.class z) ≡ Q.class (M.onCycles z)
    on-class z = refl
