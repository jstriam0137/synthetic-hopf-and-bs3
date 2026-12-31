{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemDescent where

-- Stable image of π₁₉(S⁵), with G = π₃₀(S¹⁶).
-- Unconditional statements precede the two conditional charts.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base as Sum using ()
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.HLevels using (isPropΠ; isProp×)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import FourteenthDescent public using (Stable)
open import FourteenthUpper public using (from-five)
open import FourteenthCriterion public using (Bottom; ZeroImage; EvenImage; NoThreeTorsion)
open import FourteenQuaternionicAxis public using (νd)
open import KappaConstruction using (Kappa)
open import EighthClassification using (Klein)
import MarkedSigmaSquare as Square
import FourteenthFromFive
import FourteenthBinaryChart
import FourteenthBinaryBound
import FourteenthBottom
import FifthJamesSurjection
import TernaryReversal

open FifthJamesSurjection public using () renaming (onto to james-surjection)
open FourteenthBottom public using (split; realized; necessary) renaming (twice to twice-νd)
open FourteenthBinaryBound public using (cases; even) renaming (upper to residue-bound)
open FourteenthFromFive public using (binary-upper; binary-exponent; marked; ninth; binary-image)
open import FifthRimPeriod public using (fifth; period)
  renaming (triple to triple-desuspends)
open TernaryReversal public using (test; cancel; exponent)

-- Since 6 kills the image, its doubles form the entire odd part.
OddZero = (x : Bottom) → pos 2 ℤ[ Stable ]· fst from-five x ≡ 1π' 30

private module G = GroupStr (snd Stable)

abstract
  split-test : ZeroImage ≡ ((νd ≡ 1π' 30) × OddZero)
  split-test = hPropExt (isPropΠ λ _ → G.is-set _ _)
    (isProp× (G.is-set _ _) (isPropΠ λ _ → G.is-set _ _))
    (λ p → T.rec (G.is-set _ _) (λ { (v , t) → sym t ∙ p v }) marked ,
      λ x → cong (pos 2 ℤ[ Stable ]·_) (p x) ∙ rUnitℤ· Stable (pos 2))
    (λ { (q , t) x → T.rec (G.is-set _ _) (Sum.rec (λ r → r) (_∙ q))
      (binary-image x T.∣ 1 , t x ∣₁) })

-- The whole 2-primary subgroup is G[2] under this one product test.
module AtTwo (vanish : νd ≡ 1π' 30) where
  open FourteenthFromFive.Classified vanish public using (chart; square; bracket)
    renaming (exponent to binary-period)

-- No separate hypothesis about elements of order three is needed.
module Complete (vanish : ZeroImage) where
  private module Proof = TernaryReversal.Classified vanish
  chart : GroupEquiv Klein Stable
  chart = Proof.chart

  square : fst (fst chart) ((1 , tt) , (0 , tt)) ≡ Square.value
  square = Proof.square

  bracket : Kappa (fst (fst chart) ((0 , tt) , (1 , tt)))
  bracket = Proof.bracket
