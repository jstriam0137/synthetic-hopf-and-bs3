{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AlphaBetaRise where

-- A marked, untruncated third-primary subgroup on S³ and S⁴.
-- The fourth suspension of the chosen generator is the marked
-- product on S⁷. The fifth suspension of β₁ contributes the
-- minus sign in the comparison with the first stable sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isMono; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.DoubleThree using (double; injective)
open import StemSeven.TripledStem using (q; chart)
import StemSeven.JamesCoordinates as Coord
open import StemThree.CyclicPower using (module Generated)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate; module Post; raise)
open import TenthSuspensions using (A)
open import TenthDescent using (E₅)
open import TenthUnstable using (β₁₀)
open import ThirteenSeven using (stabilize)
open import ThirteenJames using (Stable)
open import ThirteenAlphaBeta using (αβ; post; low; projects; criterion)
open import AlphaBetaThree using (G; H)
open import AlphaBetaMark public using (product; marked; three; nonzero)
open import AlphaBetaMark using (after)
import ThirdSquare as Mark
import BetaOne as B
import BetaFive as Five
import CyclicTests
open ST using (∣_∣₂)
open IsGroupHom

module Four = Coord.On q chart 15
up = iterate 15 2 4
first = fst Four.E product

private
  module M = GroupStr (snd Stable)
  module X = GroupStr (snd H)
  module Y = GroupStr (snd Four.A)
  module Test = CyclicTests.Test 2 (1 , tt) (1 , tt)
  module Compare (a : S₊∙ 6 →∙ S₊∙ 3) (e : fst double ∣ a ∣₂ ≡ ∣ B.α₁ 0 ∣₂) where
    abstract
      alpha : ∣ raise 5 2 4 a ∣₂ ≡ ∣ B.α₁ 2 ∣₂
      alpha = cong (fst (fst (Stem.step 3 1)))
        (cong (fst (fst (Stem.step 3 0))) e ∙ B.step 0) ∙ B.step 1

      change : (x : fst (A 10)) →
        fst (π'∘∙Hom 19 (raise 5 2 4 a)) x ≡ fst post x
      change = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong (ST.map (_∘∙ g)) alpha

      compute : (x : fst (A 5)) → Five.Member x → fst up product ≡ low
      compute x m = cong (fst up)
        (marked x m ∙ cong (λ z → fst (after z) x)
          (isInjective→isMono double injective (Mark.raised ∙ sym e)))
        ∙ Post.natural 15 5 2 a 4 (fst E₅ x)
        ∙ change (fst (iterate 15 5 4) (fst E₅ x))
        ∙ cong (λ z → fst post (fst (iterate 16 6 3) z)) (Five.image x m)

abstract
  first-three : pos 3 ℤ[ Four.A ]· first ≡ 1π' 17
  first-three = sym (homPresℤ· Four.E product (pos 3))
    ∙ cong (fst Four.E) three ∙ pres1 (snd Four.E)

  first-nonzero : ¬ (first ≡ 1π' 17)
  first-nonzero z = nonzero (Four.injective product
    (cong (fst Four.∂) z ∙ pres1 (snd Four.∂)))

  fourth : fst up product ≡ low
  fourth = T.rec2 (ST.squash₂ _ _) (λ { c (x , m) →
    Compare.compute (Mark.Good.a c) (Mark.Good.raised c) x m }) Mark.exists Five.exists

  stable : fst stabilize (fst up product) ≡ M.inv αβ
  stable = cong (fst stabilize) fourth ∙ projects

  zero-criterion : isInKer up product ≡ (αβ ≡ M.1g)
  zero-criterion = cong (_≡ 1π' 20) fourth ∙ criterion

module ThreeAxis = Generated H product 2 three
module FourAxis = Generated Four.A first 2 first-three

abstract
  three-injective : isMono ThreeAxis.hom
  three-injective = Test.For.mono tt ThreeAxis.hom nz nz
    where
    nz : ¬ (pos 1 ℤ[ H ]· product ≡ X.1g)
    nz z = nonzero (sym (X.·IdR product) ∙ z)

  four-injective : isMono FourAxis.hom
  four-injective = Test.For.mono tt FourAxis.hom nz nz
    where
    nz : ¬ (pos 1 ℤ[ Four.A ]· first ≡ Y.1g)
    nz z = first-nonzero (sym (Y.·IdR first) ∙ z)
