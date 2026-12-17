{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DegreeReversal where

-- Reverse the companion Toda bracket using the S²⁴ pairing.
-- The two dual α maps are known up to independent signs. This
-- suffices because the zero value transports along both axes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSuc→isSurjection)
open import Cubical.Homotopy.Group.Base using (1π')
open import HigherStems.ScalarComposition using (degree; source-degree)
open import DegreeEndpoints using (Zero)
open import ThirdEndpoints using (F; G; module Y; module Z; module Change)
open import BetaOne as B using (α₁)
import TodaReversal
import SphereDual

private
  W = S₊∙ 24
  f = α₁ 4
  g = α₁ 7
  d = degree 14 3
  d' = degree 8 3
  module Dual = TodaReversal.Dual W
  module Triple = TodaReversal.For f g d W
  module Standard = Triple.Standard (Dual.homogeneous (S₊∙ 14)) (Dual.homogeneous (S₊∙ 14))
  bottom = SphereDual.Sphere.chart 14 9
  middle = SphereDual.Sphere.chart 11 12
  top = SphereDual.Sphere.chart 8 15
  module Test = Standard.Test bottom
  module Pair = SphereDual.Pairing W
  module Left = Pair.Detect {A = S₊∙ 12} bottom top (Dual.homogeneous (S₊∙ 14))
    (SphereDual.maps-connected 14 7 15 (13 , refl)) (SphereDual.maps-connected 8 13 12 (4 , refl))
  module Right = Pair.Detect {A = S₊∙ 15} middle middle (Dual.homogeneous (S₊∙ 11))
    (SphereDual.maps-connected 11 10 12 (10 , refl)) (SphereDual.maps-connected 11 10 15 (7 , refl))
  module Output = Pair.Detect {A = S₊∙ 16} bottom top (Dual.homogeneous (S₊∙ 14))
    (SphereDual.maps-connected 14 7 15 (13 , refl)) (SphereDual.maps-connected 8 13 16 (0 , refl))

  module Lifted (v : G) (w : F)
    (a : middle ∘∙ v ≡ Dual.pre f ∘∙ bottom)
    (b : top ∘∙ w ≡ Dual.pre g ∘∙ middle) where
    module R = Test.Realization d' w v middle top top

    abstract
      first : Z.Exact ∣ v ∣₂
      first =
        (sym (source-degree 14 3 v)
          ∙ SphereDual.faithful (middle ∘∙_) (SphereDual.maps-connected 11 10 15 (7 , refl))
            ∣ v ∘∙ degree 14 3 ∣₂ (1π' 15)
            (cong ∣_∣₂ (sym (∘∙-assoc middle v (degree 14 3)) ∙ cong (_∘∙ degree 14 3) a)
              ∙ SphereDual.period 10 14 3 f bottom (source-degree 11 3 f ∙ B.three 4)
              ∙ sym (cong ∣_∣₂ (snd (post∘∙ _ middle))))) ,
        λ e → Left.nonzero (Dual.homogeneous (S₊∙ 11)) f (B.nonzero 4)
          (sym (cong ∣_∣₂ a) ∙ cong (ST.map (middle ∘∙_)) e ∙ cong ∣_∣₂ (snd (post∘∙ _ middle)))

      second : Y.Exact ∣ w ∣₂
      second =
        (sym (source-degree 11 3 w)
          ∙ SphereDual.faithful (top ∘∙_) (SphereDual.maps-connected 8 13 12 (4 , refl))
            ∣ w ∘∙ degree 11 3 ∣₂ (1π' 12)
            (cong ∣_∣₂ (sym (∘∙-assoc top w (degree 11 3)) ∙ cong (_∘∙ degree 11 3) b)
              ∙ SphereDual.period 13 11 3 g middle (source-degree 14 3 g ∙ B.three 7)
              ∙ sym (cong ∣_∣₂ (snd (post∘∙ _ top))))) ,
        λ e → Right.nonzero (Dual.homogeneous (S₊∙ 14)) g (B.nonzero 7)
          (sym (cong ∣_∣₂ b) ∙ cong (ST.map (top ∘∙_)) e ∙ cong ∣_∣₂ (snd (post∘∙ _ top)))

      zero : Test.image (1π' 16) ≡ R.evaluate (1π' 16)
      zero = Output.zero-image (Dual.homogeneous (S₊∙ 15))
        ∙ sym (cong Test.Out.classes (cong ∣_∣₂ (snd (post∘∙ (S₊∙ 16) top)))
          ∙ cong ∣_∣₂ (Pair.Zero.exchange-zero (S₊∙ 15) (S₊∙ 15)))

      reverse : Zero f g d → Zero d' w v
      reverse z = T.rec T.squash₁ (λ { (y , p , q) → subst R.Opposite.Member
        (SphereDual.faithful (top ∘∙_) (SphereDual.maps-connected 8 13 16 (0 , refl))
          y (1π' 16) (Test.Out.faithful (ST.map (top ∘∙_) y) (ST.map (top ∘∙_) (1π' 16))
            (sym q ∙ zero))) p })
        (R.reverse (sym (cong ∣_∣₂ a)) (sym (cong ∣_∣₂ b))
          (cong ∣_∣₂ (SphereDual.Degree.commute W 13 8 3 top))
          (SphereDual.lifts 8 13 15 (1 , refl)) (SphereDual.lifts 8 13 12 (4 , refl)) (1π' 16) z)

module At (x : F) (y : G) (u : Y.Killed ∣ x ∣₂) (v : Z.Killed ∣ y ∣₂) where
  abstract
    right : Zero f g d → Zero x y d
    right = Change.right f x g y (B.three 4 , B.nonzero 4) (B.three 7 , B.nonzero 7) u v

    left : Zero f g d → Zero d' x y
    left z = T.rec2 T.squash₁ (λ { (a , p) (b , q) →
      Change.left b x a y (Lifted.second a b p q) (Lifted.first a b p q) u v (Lifted.reverse a b p q z) })
      (isConnectedSuc→isSurjection (SphereDual.maps-connected 11 10 15 (7 , refl)) (Dual.pre f ∘∙ bottom))
      (isConnectedSuc→isSurjection (SphereDual.maps-connected 8 13 12 (4 , refl)) (Dual.pre g ∘∙ middle))
