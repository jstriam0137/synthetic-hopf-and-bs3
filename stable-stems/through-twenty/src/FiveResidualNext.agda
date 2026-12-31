{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiveResidualNext where

-- Raise the fibre comparison by one more degree. The two
-- vanishing statements concern different sides of the comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import LoopDetection using (Mod)
open import ColumnShift using (Connected)
open import FibreCohomology using (fibre)
open import FiveResidual using (F; Ω₄; T; Y; Clear)
import FiveResidual
import LengthFive as L
import LengthFiveClear as Row
import TestEmbedding

Comparison : Type₁
Comparison = Σ[ τ ∈ (F →∙ Y) ] Mod 5 (π'LES.fib τ) 19
Later : Type₁
Later = (A : AbGroup ℓ-zero) → Connected (T →∙ EM∙ A 24)

module At (p : L.Link) where
  open FiveResidual.At p using (module C; module D; shift)
  abstract
    comparison : Row.Period → Clear → Later → Comparison
    comparison per clear later = subst (λ Z → Σ[ τ ∈ (F →∙ Ω₄ Z) ] Mod 5 (π'LES.fib τ) 19) shift
      (D.τ , test)
      where
      test : Mod 5 (π'LES.fib D.τ) 19
      test A h = fibre (fst D.τ) (isConnectedSubtr 3 15 D.c₄) A 19
        (TestEmbedding.For.embed D.τ A 19
          (TestEmbedding.advance D.τ A 18 (D.lower A (C.At.test A h))
            (D.vanish A (subst (λ Z → Connected (Z →∙ EM∙ A 23)) (sym shift) (clear A)))
            (Row.With.vanish A h per))
          (D.later A (subst (λ Z → Connected (Z →∙ EM∙ A 24)) (sym shift) (later A))))
        (pt (Ω₄ C.T))

abstract
  exists : Row.Period → Clear → Later → PT.∥ Comparison ∥₁
  exists per one two = PT.map (λ p → At.comparison p per one two) L.exists
