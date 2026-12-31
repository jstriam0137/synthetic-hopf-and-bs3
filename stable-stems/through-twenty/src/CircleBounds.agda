{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleBounds where

-- Bound the exponent by combining any sufficiently connected
-- circle-model comparison with a finite chain of incidence pairs.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; S₊)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedFun)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import StemSeven.MooreJamesCell using (R)
open import ThreeByThree using (Period)
open import FourteenThirdCircle using (module On)
open import CircleFinite using (module Degree)
open import StemSeven.EnhancedChain using (Enhanced)
open import SevenIncidence using (Long)
open import EightIncidence using (Model)
open import CircleReach using (module From)
import StemSeven.InitialDegree as Initial
import CircleSixPair
import NineIncidence as Nine

module At (n : ℕ) where
  module D = Degree (2 + n)
  G = π'Gr (3 + n) (S₊∙ 3)
  Finite = Σ[ d ∈ ℕ ] ((x : fst G) → Period (suc d) G x)

  abstract
    factor : {X : Type₀} (i : X → R) → isConnectedFun (4 + n) i → D.Stage X → Finite
    factor {X} i conn stages = fst c , λ x → T.rec (GroupStr.is-set (snd G) _ _) (λ { (v , t) →
      cong (pos (suc (fst c)) ℤ[ G ]·_) (sym t) ∙ snd c v })
      (From.reach n i conn x)
      where
      c : Σ[ d ∈ ℕ ] ((v : S₊ (3 + n) → X) →
        Period (suc d) G (D.V (fst ∘ i ∘ v)))
      c = D.bound stages (fst ∘ i)

  module NineStages (s : Nine.Model) where
    module J = On s
    open Nine.Model s using (previous; a₁₇)
    open Model previous using (earlier; a₁₅; a₁₆)
    open Long earlier using (e; a₁₁; a₁₂; a₁₃; a₁₄)
    module E = Enhanced e using (a₁₀; a₃; a₄; a₅; a₆; a₇; a₈; a₉)
    abstract
      stages : D.Stage J.A₉.B
      stages = D.next 14 8 a₁₆ a₁₇ (Nine.Model.pointed s)
        (D.next 12 7 a₁₄ a₁₅ (Model.pointed previous)
        (D.next 10 6 a₁₂ a₁₃ (Long.pointed earlier)
        (D.next 8 5 E.a₁₀ a₁₁ (CircleSixPair.On.pointed earlier)
        (D.next 6 4 E.a₈ E.a₉ J.FiveOrder.pointed
        (D.next 4 3 E.a₆ E.a₇ J.M.degree₄
        (D.next 2 2 E.a₄ E.a₅ J.M.degree₃
        (D.start 2 1 E.a₃ (Initial.On.pointed e))))))))
