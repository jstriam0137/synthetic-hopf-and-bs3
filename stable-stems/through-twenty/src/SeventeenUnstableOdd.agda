{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenUnstableOdd where

-- No odd torsion in π_{n+17}(Sⁿ) for odd n ≥ 5.
-- The ninth sphere only needs the finite generation of the
-- seventh sphere and the twelvefold double-suspension image.

open import Cubical.Foundations.Prelude
open import PrimaryVanishing using (Free)

private module FiniteImageTest where
  -- A finitely generated source on which p acts surjectively has
  -- p-torsion-free image under every homomorphism. If this image
  -- contains all mp-fold multiples, surjectivity on the target lets
  -- us drop the factor p and test its p-torsion in the image.
  open import Cubical.Data.Nat using (ℕ; _·_)
  open import Cubical.Data.Int.Base using (pos)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (Inverse)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import RelativeMultiple using (Divisible)
  open import GeneratedFrames using (Generated)
  open import ThreeByThree using (Period)
  import PrimaryHeight
  import FiniteDivision
  open IsGroupHom

  module At (p : ℕ) {W V : AbGroup ℓ-zero}
    (f : GroupHom (AbGroup→Group W) (AbGroup→Group V))
    (gen : Generated W) (full : Divisible p (AbGroup→Group W)) where
    private
      G = AbGroup→Group V
      module A = GroupStr (snd G)
      module D = FiniteDivision.For V (pos p) using (Covers; finite)
      abstract
        covers : D.Covers {W = W} f
        covers x = T.map (λ { (v , t) → v ,
          sym (homPresℤ· f v (pos p)) ∙ cong (fst f) t }) (full x)

        image : (y : fst G) → isInIm f y → Period p G y → y ≡ A.1g
        image y m q = T.rec2 (A.is-set _ _) (λ { (x , t) (h , e) →
          sym t ∙ sym (e x) ∙ sym (homPresℤ· h (fst f x) (pos p))
            ∙ cong (fst h) (cong (pos p ℤ[ G ]·_) t ∙ q) ∙ pres1 (snd h) })
          m (D.finite {W = W} f gen covers)

    abstract
      cancel : (m : ℕ) → Inverse p m → Divisible p G →
        ((x : fst G) → isInIm f (pos (m · p) ℤ[ G ]· x)) → Free p G
      cancel m (i , t) d b x s = sym (t G x s)
        ∙ cong (pos i ℤ[ G ]·_) (image _ (T.rec T.squash₁ (λ { (y , q) →
            subst (isInIm f) (multiply G y m p ∙ cong (pos m ℤ[ G ]·_) q) (b y) }) (d x))
            (PrimaryHeight.powers G x p m ∙ cong (pos m ℤ[ G ]·_) s ∙ rUnitℤ· G (pos m)))
        ∙ rUnitℤ· G (pos i)

open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀)
open import StemSeven.TorsionTransfer using (Inverse; inverse; two)
open import StemSeven.Cyclic120 using (module Chart)
open import SeventeenUnstableGenerated using (module F; module S; module E)
import SeventeenUnstableGenerated as Gen
import UnstableInduction

import FiniteCancellation
import OddTorsionTest
import OddWordRange as W
import SeventeenCubic as C
import SeventeenOddPrimes as P
import TenthComplete

Odd : Group₀ → Type₀
Odd G = (r : ℕ) → Free (suc (2 · r)) G

module Three where
  private module N = UnstableInduction.At 7 using (G)
  abstract
    five : Free 3 (π'Gr 21 (S₊∙ 5))
    five = FiniteCancellation.At.cancel (F.G 17) 3 Gen.five C.five

    seven : Free 3 (π'Gr 23 (S₊∙ 7))
    seven = FiniteCancellation.At.cancel (S.G 17) 3 Gen.seven C.seven

    nine : Free 3 (π'Gr 25 (S₊∙ 9))
    nine = FiniteImageTest.At.cancel 3 {S.G 17} {N.G 17} C.Division.E² Gen.seven C.seven
      4 (inverse 3 4 1 1 refl) C.nine (C.Division.twelvefold (Chart.period 5 _ (TenthComplete.stable 3)))

    eleven : Free 3 (π'Gr 27 (S₊∙ 11))
    eleven = FiniteCancellation.At.cancel (E.G 17) 3 Gen.eleven C.eleven

private
  module Above (p : ℕ) (u : Inverse p 2) (v : Inverse p 3)
    (five : Free p (π'Gr 21 (S₊∙ 5))) where
    abstract
      seven : Free p (π'Gr 23 (S₊∙ 7))
      seven = W.At.above 16 2 p tt (W.three u v) five

      nine : Free p (π'Gr 25 (S₊∙ 9))
      nine = W.At.above 16 4 p tt (W.two u v) seven

      eleven : Free p (π'Gr 27 (S₊∙ 11))
      eleven = W.At.above 16 6 p tt (W.two u v) nine

  module Away (p : ℕ) (u : Inverse p 2) (v : Inverse p 3) (w : Inverse p 5) where
    abstract
      five : Free p (π'Gr 21 (S₊∙ 5))
      five = FiniteCancellation.At.cancel (F.G 17) p Gen.five (P.Away.five p u v w)
    open Above p u v five public

  module Five where
    abstract
      five : Free 5 (π'Gr 21 (S₊∙ 5))
      five = FiniteCancellation.At.cancel (F.G 17) 5 Gen.five P.Five.five
    open Above 5 (inverse 5 2 3 1 refl) (inverse 5 3 2 1 refl) five public

abstract
  five : Odd (π'Gr 21 (S₊∙ 5))
  five = OddTorsionTest.At.vanish _ Away.five Three.five Five.five

  seven : Odd (π'Gr 23 (S₊∙ 7))
  seven = OddTorsionTest.At.vanish _ Away.seven Three.seven Five.seven

  nine : Odd (π'Gr 25 (S₊∙ 9))
  nine = OddTorsionTest.At.vanish _ Away.nine Three.nine Five.nine

  eleven : Odd (π'Gr 27 (S₊∙ 11))
  eleven = OddTorsionTest.At.vanish _ Away.eleven Three.eleven Five.eleven

  thirteen : Odd (π'Gr 29 (S₊∙ 13))
  thirteen r = W.At.above 16 8 _ tt (W.one (two r)) (eleven r)

  fifteen : Odd (π'Gr 31 (S₊∙ 15))
  fifteen r = W.At.above 16 10 _ tt (W.one (two r)) (thirteen r)

  seventeen : Odd (π'Gr 33 (S₊∙ 17))
  seventeen r = W.At.above 16 12 _ tt (W.one (two r)) (fifteen r)

  nineteen : Odd (π'Gr 35 (S₊∙ 19))
  nineteen r = W.At.above 16 14 _ tt (W.one (two r)) (seventeen r)
