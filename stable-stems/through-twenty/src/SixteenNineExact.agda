{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenNineExact where

-- The boundary one degree down is killed by 2. Thus every double
-- in the seventh stable stem is an integral Hopf invariant on S¹⁰.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import NineLetterFibre public
import LoopBoundary
import FifteenNineDescent as D
import JamesSuspension
import FifteenThroughSeven as F

module Ten = JamesSuspension.Next 8 23
E₁₀ = Ten.E
P₁₀ = Ten.Current.attaching

module At (h : James) (p : Agreement h) where
  open On h p public
  private module A = LoopBoundary.Along {X = S₊∙ 9} {Y = S₊∙ 18} h j (λ _ → refl)
  open LoopBoundary.Along {X = S₊∙ 9} {Y = S₊∙ 18} h j (λ _ → refl) 24 upper public using (killed)

  abstract
    doubles : (x : fst Y) → isInIm (H h) (pos 2 ℤ[ Y ]· x)
    doubles x = hit _ (homPresℤ· delta x (pos 2)
      ∙ D.ker₉ _ (A.killed 23 lower x))

abstract
  onto : isSurjective E₁₀
  onto = Ten.InRange.from-kernel (3 , refl) (2 , refl) D.V.bound D.wν²
    (Ten.Previous.killed D.V.generator) F.Kernel.live₁₀

  kernel : (x : fst A₁₀) → isInKer E₁₀ x → isInIm P₁₀ x
  kernel = Ten.Current.preimage (2 , refl) (1 , refl)

  killed : (x : fst Y) → isInKer E₁₀ (fst P₁₀ x)
  killed = Ten.Current.killed
