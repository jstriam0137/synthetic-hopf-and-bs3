{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ZeroDifferentialCohomology where

-- If both actual differentials of a short complex vanish, its genuine
-- cycle/image quotient is equivalent to its middle abelian group.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.SplitImageQuotient as Split
import HopfInvariantOne.Comparison.Homology as HC

module Construction {ℓ} (C : HC.ShortComplex ℓ)
  (incoming-zero : (x : HC.ShortComplex.Incoming C .fst)
    → HC.ShortComplex.incoming C .fst x ≡ AbGroupStr.0g (HC.ShortComplex.Middle C .snd))
  (outgoing-zero : (x : HC.ShortComplex.Middle C .fst)
    → HC.ShortComplex.outgoing C .fst x ≡ AbGroupStr.0g (HC.ShortComplex.Outgoing C .snd)) where
  private
    module C = HC.ShortComplex C
    module H = HC.Construction C
    module M = AbGroupStr (C.Middle .snd)

  project : AbGroupHom H.Cycles C.Middle
  project = fst , makeIsGroupHom (λ _ _ → refl)

  section : AbGroupHom C.Middle H.Cycles
  section .fst x = x , outgoing-zero x
  section .snd = makeIsGroupHom (λ _ _ → H.cycle≡ refl)

  private
    decomposition : (x : H.Cycles .fst)
      → H.boundaryHom .fst (AbGroupStr.0g (C.Incoming .snd)) ≡ H.Zg._-_ x (section .fst (project .fst x))
    decomposition x = H.cycle≡ (IsGroupHom.pres1 (C.incoming .snd) ∙ sym (M.+InvR (x .fst)))

    module Result = Split.Construction C.Incoming H.Cycles C.Middle H.boundaryHom project section
      (λ _ → AbGroupStr.0g (C.Incoming .snd)) incoming-zero (λ _ → refl) decomposition

  equivalence : AbGroupEquiv H.Homology C.Middle
  equivalence = Result.equivalence

  on-class : (x : H.Cycles .fst) → equivalence .fst .fst (H.class x) ≡ x .fst
  on-class x = refl
