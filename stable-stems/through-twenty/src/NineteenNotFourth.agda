{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenNotFourth where

-- Sq⁴ on the fivefold loop space rules out a fourfold desuspension.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module NineteenDetection where
  -- The class on Ω³S¹⁸ extends uniquely in degree 30 across the
  -- looped double unit. On Ω⁵S²⁰ its fourth square is nonzero.

  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Pointed
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.HITs.Susp using (toSuspPointed)
  open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^→; Ω→pres∙)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import SphericalPower using (K)
  import TripleLoopDetection

  private module NineteenBottom where
    -- The class on Ω³S¹⁸ extends uniquely in degree 30 across the
    -- looped double unit. On Ω⁵S²⁰ its fourth square is nonzero.
    module B = TripleLoopDetection.Bottom 12 using (add; j)
    import DoubleUnit
    import SphericalLoopDetection
    open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
    open import Cubical.Data.Bool using (true)

    module U = DoubleUnit.On (S₊∙ 18) using (j)
    j : Ω (Ω (Ω (S₊∙ 18))) →∙ Ω (Ω (Ω (Ω (Ω (S₊∙ 20)))))
    j = Ω^→ 3 U.j
    i : Ω (S₊∙ 16) →∙ Ω (Ω (Ω (Ω (Ω (S₊∙ 20)))))
    i = j ∘∙ B.j

    abstract
      add : (x y : typ (Ω (S₊∙ 16))) → fst i (x ∙ y) ≡ fst i x ∙ fst i y
      add x y = cong (fst j) (B.add x y) ∙ Ω→pres∙ (Ω^→ 2 U.j) _ _

      connected : isConnectedFun 32 (fst j)
      connected = isConnectedΩ^→ 34 3 U.j (isConnectedComp _ _ 35
        (isConnectedΩ→ 35 (toSuspPointed (S₊∙ 19))
          (isConnectedFunSubtr 36 2 _ (isConnectedσ 18 {A = S₊∙ 19} (sphereConnected 19))))
        (isConnectedFunSubtr 35 1 _ (isConnectedσ 17 {A = S₊∙ 18} (sphereConnected 18))))

      odd : choose₂ 15 4 ≡ true
      odd = refl

    module D = SphericalLoopDetection 13 3 (10 , refl) odd (S₊∙ 20) i add

  module B = TripleLoopDetection.Bottom 12 using (j)
  import DoubleUnit
  import ModTwoWhitehead
  module E = ModTwoWhitehead.At 12 using (module Extend)

  open NineteenBottom using (module D; j; connected)

  abstract
    along : {X Y : Type₀} (f : X → Y) → isConnectedFun 32 f →
      (v : X → K 30) → Σ[ w ∈ (Y → K 30) ] w ∘ f ≡ v
    along f c v = fst (isOfHLevelPrecomposeConnected 0 32
      (λ _ → K 30 , hLevelEM ℤ/2 30) f c v)

    extend : D.Extension
    extend u = T.map (λ { (v , p) →
      let w = along (fst j) connected v
      in fst w , cong (λ z → z ∘ fst B.j) (snd w) ∙ p })
      (E.Extend.exists (D.M.ρ ∘ u))

    detects : T.∥ D.Witness ∥₁
    detects = D.detect extend

open import Cubical.Homotopy.Loopspace using (Ω^→)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr; isConnectedΩ^→)
import TripleLoopSquare as L

import SquareObstruction

module J = L.Comparison 17
w = J.A.W.w
C = J.C
module Test = SquareObstruction.At.For 3 9 w using (module Given)
open Test.Given (T.map (L.Pull.pull (Ω^→ 4 J.model) 30 4
  (isConnectedFunSubtr 35 18 _ (isConnectedΩ^→ 56 4 J.model J.connected)))
  NineteenDetection.detects) public using (blocked; nonzero)
