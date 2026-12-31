{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeMiddleReadings where

-- Restrictions of the two equations to the two binary factors.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
open import AdamsTerms using (H)
open IsGroupHom

open import SteenrodCoefficient using (module Window)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)

open import TowerProbeEquations using (target; module I; module C)
open import ProbeTargetCover using (h)
open import ProbeMiddleSpan using (s₄₂; s₆; s₅₂; s₇)
open import ProbeAxesValues using (module Third; module Second; u₄₈; u₅₁)
open import TowerProbe using (G)
open import ProbeEquationReadings using (module Selector; module On; module R; module V)

module Along (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  module A = On c e

  module R61 (ext : Window.Basis.Extend 47 13) (w : Word → Bool) where
    module S = Selector 47 13 ext w
    row : AbGroupHom (H target 61) Scalars
    row = compGroupHom (coHomHom∙ 61 A.L.u) S.χ

    abstract
      on₄₂ : fst row s₄₂ ≡ S.bit 12 (4 ∷ 2 ∷ 4 ∷ 3 ∷ [])
      on₄₂ = cong (fst S.χ) (SqRed⁺-natural 57 4 A.L.u (SqRed⁺ 55 2 ∣ h ∣₂)
          ∙ cong (SqRed⁺ 57 4) (SqRed⁺-natural 55 2 A.L.u ∣ h ∣₂
          ∙ cong (SqRed⁺ 55 2) (A.L.primary ∙ Third.base)))
        ∙ S.reads 12 (4 ∷ 2 ∷ 4 ∷ 3 ∷ []) (SqRed⁺ 57 4 (SqRed⁺ 55 2 (SqRed⁺ 51 4 (SqRed⁺ 48 3 u₄₈))))
          (R.R.word-agrees 48 (4 ∷ 2 ∷ 4 ∷ 3 ∷ []) u₄₈) tt
      on₆ : fst row s₆ ≡ S.bit 12 (6 ∷ 4 ∷ 3 ∷ [])
      on₆ = cong (fst S.χ) (SqRed⁺-natural 55 6 A.L.u ∣ h ∣₂
          ∙ cong (SqRed⁺ 55 6) (A.L.primary ∙ Third.base))
        ∙ S.reads 12 (6 ∷ 4 ∷ 3 ∷ []) (SqRed⁺ 55 6 (SqRed⁺ 51 4 (SqRed⁺ 48 3 u₄₈)))
          (R.R.word-agrees 48 (6 ∷ 4 ∷ 3 ∷ []) u₄₈) tt

  module R62 (ext : Window.Basis.Extend 47 14) (w : Word → Bool) where
    module S = Selector 47 14 ext w
    row : AbGroupHom (H target 62) Scalars
    row = compGroupHom (coHomHom∙ 62 A.L.u) S.χ

    abstract
      on₅₂ : fst row s₅₂ ≡ S.bit 12 (5 ∷ 2 ∷ 4 ∷ 3 ∷ [])
      on₅₂ = cong (fst S.χ) (SqRed⁺-natural 57 5 A.L.u (SqRed⁺ 55 2 ∣ h ∣₂)
          ∙ cong (SqRed⁺ 57 5) (SqRed⁺-natural 55 2 A.L.u ∣ h ∣₂
          ∙ cong (SqRed⁺ 55 2) (A.L.primary ∙ Third.base)))
        ∙ S.reads 12 (5 ∷ 2 ∷ 4 ∷ 3 ∷ []) (SqRed⁺ 57 5 (SqRed⁺ 55 2 (SqRed⁺ 51 4 (SqRed⁺ 48 3 u₄₈))))
          (R.R.word-agrees 48 (5 ∷ 2 ∷ 4 ∷ 3 ∷ []) u₄₈) tt
      on₇ : fst row s₇ ≡ S.bit 12 (7 ∷ 4 ∷ 3 ∷ [])
      on₇ = cong (fst S.χ) (SqRed⁺-natural 55 7 A.L.u ∣ h ∣₂
          ∙ cong (SqRed⁺ 55 7) (A.L.primary ∙ Third.base))
        ∙ S.reads 12 (7 ∷ 4 ∷ 3 ∷ []) (SqRed⁺ 55 7 (SqRed⁺ 51 4 (SqRed⁺ 48 3 u₄₈)))
          (R.R.word-agrees 48 (7 ∷ 4 ∷ 3 ∷ []) u₄₈) tt

  module V61 (ext : Window.Basis.Extend 50 10) (w : Word → Bool) where
    module S = Selector 50 10 ext w
    row : AbGroupHom (H target 61) Scalars
    row = compGroupHom (coHomHom∙ 61 A.J′.u) S.χ

    abstract
      on₄₂ : fst row s₄₂ ≡ S.bit 12 (4 ∷ 2 ∷ 3 ∷ 1 ∷ [])
      on₄₂ = cong (fst S.χ) (SqRed⁺-natural 57 4 A.J′.u (SqRed⁺ 55 2 ∣ h ∣₂)
          ∙ cong (SqRed⁺ 57 4) (SqRed⁺-natural 55 2 A.J′.u ∣ h ∣₂
          ∙ cong (SqRed⁺ 55 2) (A.J′.primary ∙ Second.base)))
        ∙ S.reads 12 (4 ∷ 2 ∷ 3 ∷ 1 ∷ []) (SqRed⁺ 57 4 (SqRed⁺ 55 2 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u₅₁))))
          (V.R.word-agrees 51 (4 ∷ 2 ∷ 3 ∷ 1 ∷ []) u₅₁) tt
      on₆ : fst row s₆ ≡ S.bit 12 (6 ∷ 3 ∷ 1 ∷ [])
      on₆ = cong (fst S.χ) (SqRed⁺-natural 55 6 A.J′.u ∣ h ∣₂
          ∙ cong (SqRed⁺ 55 6) (A.J′.primary ∙ Second.base))
        ∙ S.reads 12 (6 ∷ 3 ∷ 1 ∷ []) (SqRed⁺ 55 6 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u₅₁)))
          (V.R.word-agrees 51 (6 ∷ 3 ∷ 1 ∷ []) u₅₁) tt

  module V62 (ext : Window.Basis.Extend 50 11) (w : Word → Bool) where
    module S = Selector 50 11 ext w
    row : AbGroupHom (H target 62) Scalars
    row = compGroupHom (coHomHom∙ 62 A.J′.u) S.χ

    abstract
      on₅₂ : fst row s₅₂ ≡ S.bit 12 (5 ∷ 2 ∷ 3 ∷ 1 ∷ [])
      on₅₂ = cong (fst S.χ) (SqRed⁺-natural 57 5 A.J′.u (SqRed⁺ 55 2 ∣ h ∣₂)
          ∙ cong (SqRed⁺ 57 5) (SqRed⁺-natural 55 2 A.J′.u ∣ h ∣₂
          ∙ cong (SqRed⁺ 55 2) (A.J′.primary ∙ Second.base)))
        ∙ S.reads 12 (5 ∷ 2 ∷ 3 ∷ 1 ∷ []) (SqRed⁺ 57 5 (SqRed⁺ 55 2 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u₅₁))))
          (V.R.word-agrees 51 (5 ∷ 2 ∷ 3 ∷ 1 ∷ []) u₅₁) tt
      on₇ : fst row s₇ ≡ S.bit 12 (7 ∷ 3 ∷ 1 ∷ [])
      on₇ = cong (fst S.χ) (SqRed⁺-natural 55 7 A.J′.u ∣ h ∣₂
          ∙ cong (SqRed⁺ 55 7) (A.J′.primary ∙ Second.base))
        ∙ S.reads 12 (7 ∷ 3 ∷ 1 ∷ []) (SqRed⁺ 55 7 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u₅₁)))
          (V.R.word-agrees 51 (7 ∷ 3 ∷ 1 ∷ []) u₅₁) tt
