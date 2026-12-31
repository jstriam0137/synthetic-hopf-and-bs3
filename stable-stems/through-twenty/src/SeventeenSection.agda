{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventeenSection where

-- The parity H₁₆ of a lift of W₁₇ is nonzero. Correct any
-- this value before desuspending to S¹⁵ as in SixteenUpperParity.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module SeventeenHopfObstruction where
  private module SeventeenNotDouble where
    -- The class Sq² on Ω³S¹⁸ obstructs a double desuspension of W₁₇.
    import TripleLoopSquare as L
    import TripleLoopDetection
    import SquareObstruction

    module J = L.Comparison 15
    w = J.A.W.w
    module Test = SquareObstruction.At.For 1 11 w
    open Test.Given (T.map (L.At.detect 15 30 2 (16 , refl))
      TripleLoopDetection.Seventeen.detects) public using (blocked; nonzero)

  import Cubical.Foundations.HLevels
  open import Cubical.Data.Unit using (tt)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'; 1π')
  open import Cubical.Algebra.Group.Morphisms
  import JamesInvariant
  import JamesSuspension
  import HopfKernel.Brunerie as W
  module Test = SeventeenNotDouble
  import SquareOrder
  open IsGroupHom

  module Fifteen = JamesInvariant.James 13 28 (12 , refl) (11 , refl)
  module Sixteen = JamesSuspension.Next 14 29
  module Seventeen = W.Critical 15

  A₁₆ = Fifteen.Y
  E₁₅ = Fifteen.E
  E₁₆ = Sixteen.E
  E₁₇ = Seventeen.E
  H₁₆ = Fifteen.H
  w = Seventeen.square

  abstract
    onto : isSurjective E₁₆
    onto = Sixteen.InRange.onto (15 , refl) (14 , refl)
      (JamesSuspension.Integral.injective 30 Sixteen.J.W.w (SquareOrder.EvenSquare.On.infinite 14 tt))

    blocked : (x : π' 31 (S₊∙ 15)) → fst E₁₆ (fst E₁₅ x) ≡ w → Empty.⊥
    blocked = Test.blocked

    live : w ≡ 1π' 33 → Empty.⊥
    live p = blocked (1π' 31) (cong (fst E₁₆) (pres1 (snd E₁₅)) ∙ pres1 (snd E₁₆) ∙ sym p)

    hopf : (x : fst A₁₆) → fst E₁₆ x ≡ w → isInKer H₁₆ x → Empty.⊥
    hopf x q p = T.rec Empty.isProp⊥ (λ { (v , t) → blocked v (cong (fst E₁₆) t ∙ q) })
      (Fifteen.exact x p)

open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
import Cubical.Algebra.Group.Properties
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import StableStems.ClassicalLow using (first; first-at-one)
open import LowProducts using (η)
open SeventeenHopfObstruction public
open IsGroupHom

rise = compGroupHom E₁₆ E₁₇
from-fifteen = compGroupHom E₁₅ rise

private
  module B = GroupStr (snd Fifteen.Z)
  z = ST.∣ η 26 ∣₂
  abstract
    cases : (x : fst Fifteen.Z) → (x ≡ B.1g) ⊎ (x ≡ z)
    cases x = let e = first 26 in ℤ/2-elim
      {A = λ i → fst (fst e) i ≡ x → (x ≡ B.1g) ⊎ (x ≡ z)}
      (λ p → inl (sym p ∙ pres1 (snd e)))
      (λ p → inr (sym p ∙ first-at-one 26))
      (invEq (fst e) x) (secEq (fst e) x)

abstract
  value : (x : fst A₁₆) → fst E₁₆ x ≡ w → fst H₁₆ x ≡ z
  value x t = Sum.rec (λ p → Empty.rec (hopf x t p)) (λ p → p) (cases (fst H₁₆ x))
