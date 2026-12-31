{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiveResidual where

-- The first exceptional column gives a comparison of the double
-- suspension fibre with the fourth loop space of the cone of 5.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (push)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import LoopDetection using (Mod)
open import ColumnShift using (Connected)
open import FibreCohomology using (fibre)
import FiveHopfBase as Cone
import LengthFive as L
import LengthFiveTest
import DesuspendTest
import TestEmbedding

j = L.F.S.j
module Q = π'LES j
F = Q.fib
Ω₄ : Pointed₀ → Pointed₀
Ω₄ Z = Ω (Ω (Ω (Ω Z)))
T = Cone.T
Y = Ω₄ T

Comparison : Type₁
Comparison = Σ[ τ ∈ (F →∙ Y) ] Mod 5 (π'LES.fib τ) 18
Clear : Type₁
Clear = (A : AbGroup ℓ-zero) → Connected (T →∙ EM∙ A 23)

module At (p : L.Link) where
  module C = LengthFiveTest.With p
  module D = DesuspendTest.Four {X = F} C.u Cone.connected

  shift : C.T ≡ T
  shift = ΣPathP (refl , push (pt L.K))

  abstract
    comparison : Clear → Comparison
    comparison clear = subst (λ Z → Σ[ τ ∈ (F →∙ Ω₄ Z) ] Mod 5 (π'LES.fib τ) 18) shift
      (D.τ , test)
      where
      test : Mod 5 (π'LES.fib D.τ) 18
      test A h = fibre (fst D.τ) (isConnectedSubtr 3 15 D.c₄) A 18
        (TestEmbedding.For.embed D.τ A 18 (D.lower A (C.At.test A h))
          (D.vanish A (subst (λ Z → Connected (Z →∙ EM∙ A 23)) (sym shift) (clear A))))
        (pt (Ω₄ C.T))

abstract
  exists : Clear → PT.∥ Comparison ∥₁
  exists clear = PT.map (λ p → At.comparison p clear) L.exists
