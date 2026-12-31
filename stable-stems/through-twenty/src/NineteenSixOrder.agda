{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenSixOrder where

-- For a binary lift x of σ², the class 8x lies in the Whitehead
-- line with nonzero Hopf invariant. Thus 16x is its unique nonzero
-- invisible element, and 32x vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _^_; snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ChosenCharts using (C)
open import ThreeByThree using (send; Period)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import NineteenSixExact using (A₆; Y; H; sixteen)
open import NineteenLowUpper using (A₇)
open import NineteenSquareLine using (first; mark)
open import NineteenSixBound using (E₆; attach)
open import NineteenSixSaturation using (i; d; cover)
import NineteenSixReading as R
import SixJames
import BinaryLineParity
open IsGroupHom

Long : fst A₆ → Type₀
Long x = Period 32 A₆ x × (¬ Period 16 A₆ x)
Exponent : Type₀
Exponent = (k : ℕ) (x : fst A₇) → Period (2 ^ k) A₇ x → Period 8 A₇ x

module From (mono : isInjective d) (period : Exponent) where
  private
    module V = Chart 15 (C 16) idGroupEquiv
    abstract
      nonzero : ¬ Period 8 Y first
      nonzero q = snotz (V.detect 8 (mono _ (homPresℤ· d V.generator (pos 8)
        ∙ sym (homPresℤ· attach (fst i V.generator) (pos 8))
        ∙ cong (fst attach) (cong (pos 8 ℤ[ Y ]·_) mark ∙ q) ∙ pres1 (snd attach))))

  module On (h : SixJames.James) (p : SixJames.Agreement h) where
    private
      module P = R.On h p
      module Line = BinaryLineParity.At E₆ (H h) attach i cover P.detects P.even

    abstract
      order : (x : fst A₆) → fst (H h) x ≡ first → (k : ℕ) → Period (2 ^ k) A₆ x → Long x
      order x q k t = Line.Test.up k x t 16 twice (sixteen _) ,
        λ u → nonzero (subst (Period 8 Y) q (Line.Test.down k x t 8 eight mono u))
        where
        eight : Period 8 A₇ (fst E₆ x)
        eight = period k _ (send {n = 2 ^ k} E₆ x t)
        twice : Period 16 A₇ (fst E₆ x)
        twice = multiply A₇ (fst E₆ x) 2 8 ∙ cong (pos 2 ℤ[ A₇ ]·_) eight ∙ rUnitℤ· A₇ (pos 2)

      exists : T.∥ Σ[ x ∈ fst A₆ ] (fst (H h) x ≡ first) × Long x ∥₁
      exists = T.map (λ { (x , q , k , t) → x , q , order x q k t }) P.lift
