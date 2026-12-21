{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AlphaBetaSubgroup where

-- The class on S⁵ and its next two suspensions all have order three.
-- In the stable group one can recover the unique coefficient of any
-- value of multiplication by ν without choosing a chart of stem 13.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.CyclicPower using (module Generated)
open import ThreeByThree using (send; Period)
open import CyclicTests using (module Test)
open import FiveSuspensionReflection using (module Degree)
open Degree 16 using (E₅)
open import AlphaBetaFive using (second; three; reflect)
open import ThirteenJames using (Stable)
open import ThirteenAlphaBeta public using (αβ)
open import FibreSeventeen public using (nonzero)
open import ThirteenImage using (ν-action; image; at-beta; module Axis)
open import TenthMarks using (β₁)
import ThirteenFive as Five
import SixthReflection as Six
import ThirteenSeven as Seven
import ThirteenAlphaBeta as Product

module Mark (G : Group₀) (x : fst G) (t : Period 3 G x) (live : ¬ (x ≡ GroupStr.1g (snd G))) where
  open Generated G x 2 t public using (map; hom)
  private
    module X = GroupStr (snd G)
    module K = Test 2 (1 , tt) (1 , tt)
  abstract
    one : fst hom (1 , tt) ≡ x
    one = X.·IdR _
    injective : isMono hom
    injective = K.For.mono tt hom nz nz
      where
      nz : ¬ (pos 1 ℤ[ G ]· x ≡ X.1g)
      nz z = live (sym one ∙ z)

abstract
  five : ¬ (second ≡ 1π' 18)
  five z = nonzero (transport Six.criterion z)

  six : ¬ (fst E₅ second ≡ 1π' 19)
  six z = five (reflect z)

  seven : ¬ (Product.low ≡ 1π' 20)
  seven z = nonzero (transport Product.criterion z)

module OnFive = Mark Five.A second three five
module OnSix = Mark Six.A (fst E₅ second) (send {n = 3} E₅ second three) six
module OnSeven = Mark Seven.A₇ Product.low Product.low-three seven
module StableAxis = Mark Stable αβ Product.three nonzero

import ImageCoordinate
module Read = ImageCoordinate.Along ν-action Axis.hom StableAxis.injective image
open Read public using (coefficient; factor)

abstract
  marked : fst coefficient β₁ ≡ (1 , tt)
  marked = Read.read β₁ (1 , tt) (at-beta ∙ sym StableAxis.one)
