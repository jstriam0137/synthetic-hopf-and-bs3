{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdSquareRead where

-- For a suspended three-class g : S⁸ → S⁵, any three-class a on S³
-- with E²a = g has nonzero composite a ∘ Eg. The choice of left
-- factor in the two-cell test is removed using the stable third stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Third using (third-stem)
open import StemSeven.DoubleThree using (double; injective)
open import StemSeven.TripleSix using (twelve)
open import StemSeven.TorsionTransfer using (inverse; eight)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.HopfPrimary using (module Three)
open import TripleSphereFibre using (module F; X; Y)
open import TripleSphereAction using (post)
open import ThirdEndpoints using (module Axis)
open import SuspendedClasses using (up∙; module Right)
open import CellObstruction using (Period)
import ShortCircleProduct
import LiteralRise

G = π'Gr 5 (S₊∙ 3)
A = π'Gr 8 (S₊∙ 3)

private
  open IsGroupHom
  module D = Axis 0
  module R = LiteralRise.From 7 (S₊∙ 5)
  module Six = Chart 23 (Three.G 6) (third-stem 6)
  e = fst (Three.stabilize 6)

module With (p₄ : Period 3 4 Y) (p₅ : Period 1 5 Y) (p₆ : Period 1 6 Y)
  (q₈ : Period 9 8 X) (p₈ : Period 9 8 Y)
  (p₉ : Period 1 9 Y) (p₁₀ : Period 1 10 Y) (q₁₂ : Period 9 12 X)
  (nine : Period 3 8 (S₊∙ 3)) (a : S₊∙ 6 →∙ S₊∙ 3) (g₀ : S₊∙ 7 →∙ S₊∙ 4) where

  g = suspFun∙ (fst g₀)
  module At (raised : fst double ∣ a ∣₂ ≡ ∣ g ∣₂)
    (three : D.Killed ∣ g ∣₂) (nz : ¬ (∣ g ∣₂ ≡ 1π' 8)) where
    private
      pre = Right.pre g (S₊∙ 3)
      module Test = ShortCircleProduct.Through.With 4 (4 , refl)
        p₄ p₅ p₆ q₈ p₈ p₉ p₁₀ q₁₂ g₀

      abstract
        survives : ¬ isInIm (F.A→B 13) ∣ up∙ 6 g ∣₂
        survives = T.rec isProp⊥ λ { (x , q) →
          nz (sym (snd (eight 1) D.G ∣ g ∣₂ three)
            ∙ cong (pos (fst (eight 1)) ℤ[ D.G ]·_)
              (sym (retEq e _) ∙ cong (invEq e)
                (homPresℤ· (R.rise 6) ∣ g ∣₂ (pos 8)
                  ∙ cong (pos 8 ℤ[ Three.G 6 ]·_) (sym (R.compare 6 g) ∙ sym q ∙ post 3 6 x)
                  ∙ sym (multiply (Three.G 6) x 8 3) ∙ Six.period x
                  ∙ sym (pres1 (snd (R.rise 6)))) ∙ retEq e _)
            ∙ rUnitℤ· D.G (pos (fst (eight 1)))) }

        multiple : (x : fst G) → Σ[ n ∈ ℕ ] pos n ℤ[ G ]· ∣ a ∣₂ ≡ pos 4 ℤ[ G ]· x
        multiple x = fst u , isInjective→isMono double injective
          (homPresℤ· double ∣ a ∣₂ (pos (fst u))
            ∙ cong (pos (fst u) ℤ[ D.G ]·_) raised ∙ snd u)
          where
          y : fst G
          y = pos 4 ℤ[ G ]· x
          u : Σ[ n ∈ ℕ ] pos n ℤ[ D.G ]· ∣ g ∣₂ ≡ fst double y
          u = D.multiple _ _ (three , nz)
            (sym (homPresℤ· double y (pos 3)) ∙ cong (fst double) (sym (multiply G x 3 4)
              ∙ twelve x) ∙ pres1 (snd double))

    abstract
      nonzero : ¬ (∣ a ∘∙ suspFun∙ (fst g) ∣₂ ≡ 1π' 9)
      nonzero z = T.rec isProp⊥ (λ { (b , live) → live
        (sym (snd (inverse 3 4 1 1 refl) A _ (nine (fst pre ∣ b ∣₂)))
          ∙ cong (pos 1 ℤ[ A ]·_) (sym (homPresℤ· pre ∣ b ∣₂ (pos 4))
            ∙ cong (fst pre) (sym (snd (multiple ∣ b ∣₂)))
            ∙ homPresℤ· pre ∣ a ∣₂ (pos (fst (multiple ∣ b ∣₂)))
            ∙ cong (pos (fst (multiple ∣ b ∣₂)) ℤ[ A ]·_) z
            ∙ rUnitℤ· A (pos (fst (multiple ∣ b ∣₂)))) ∙ rUnitℤ· A (pos 1)) })
        (Test.detects survives)
