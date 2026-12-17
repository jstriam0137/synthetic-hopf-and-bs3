{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenReversed where

-- At 3, a zero value of ⟨b, 3, α₁⟩ would dualize against S³⁶ to a zero
-- value of ⟨α₁, 3, α₂⟩, up to independent signs on the two letters.
-- The target sphere S¹³ is just large enough to reflect this zero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSuc→isSurjection)
open import Cubical.Homotopy.Group.Base using (1π'; π'Gr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import DegreeEndpoints using (Zero)
open import ElevenEndpoints as E using (F; G; module Y; module Z)
open import BetaOne as B using (α₁)
import HigherStems.Toda as Toda
import TodaReversal
import SphereDual

private
  W = S₊∙ 36
  α = α₁ 15
  d = degree 19 3
  d' = degree 15 3
  module Dual = TodaReversal.Dual W
  bottom = SphereDual.Sphere.chart 22 13
  middle = SphereDual.Sphere.chart 15 20
  top = SphereDual.Sphere.chart 12 23
  module Pair = SphereDual.Pairing W
  module Left = Pair.Detect {A = S₊∙ 20} bottom top (Dual.homogeneous (S₊∙ 22))
    (SphereDual.maps-connected 22 11 23 (21 , refl)) (SphereDual.maps-connected 12 21 20 (4 , refl))
  module Right = Pair.Detect {A = S₊∙ 23} middle (SphereDual.Sphere.chart 19 16)
    (Dual.homogeneous (S₊∙ 15))
    (SphereDual.maps-connected 15 18 16 (14 , refl)) (SphereDual.maps-connected 19 14 23 (15 , refl))
  module Output = Pair.Detect {A = S₊∙ 24} bottom top (Dual.homogeneous (S₊∙ 22))
    (SphereDual.maps-connected 22 11 23 (21 , refl)) (SphereDual.maps-connected 12 21 24 (0 , refl))

  module At (b : S₊∙ 20 →∙ S₊∙ 13)
    (p : pos 3 ℤ[ π'Gr 19 (S₊∙ 13) ]· ∣ b ∣₂ ≡ 1π' 20)
    (nz : ¬ (∣ b ∣₂ ≡ 1π' 20)) where
    module Triple = TodaReversal.For b d α W
    module Standard = Triple.Standard (Dual.homogeneous (S₊∙ 19)) (Dual.homogeneous (S₊∙ 22))
    module Test = Standard.Test bottom

    module Lifted (f : F) (g : G)
      (u : top ∘∙ f ≡ Dual.pre α ∘∙ middle)
      (v : middle ∘∙ g ≡ Dual.pre b ∘∙ bottom) where
      module R = Test.Realization f d' g middle middle top

      abstract
        first : Y.Exact ∣ f ∣₂
        first =
          (sym (source-degree 15 3 f)
            ∙ SphereDual.faithful (top ∘∙_) (SphereDual.maps-connected 12 21 16 (8 , refl))
              ∣ f ∘∙ degree 15 3 ∣₂ (1π' 16)
              (cong ∣_∣₂ (sym (∘∙-assoc top f (degree 15 3)) ∙ cong (_∘∙ degree 15 3) u)
                ∙ SphereDual.period 21 15 3 α middle (source-degree 22 3 α ∙ B.three 15)
                ∙ sym (cong ∣_∣₂ (snd (post∘∙ _ top))))) ,
          λ e → Right.nonzero (Dual.homogeneous (S₊∙ 22)) α (B.nonzero 15)
            (sym (cong ∣_∣₂ u) ∙ cong (ST.map (top ∘∙_)) e ∙ cong ∣_∣₂ (snd (post∘∙ _ top)))

        second : Z.Exact ∣ g ∣₂
        second =
          (sym (source-degree 22 3 g)
            ∙ SphereDual.faithful (middle ∘∙_) (SphereDual.maps-connected 15 18 23 (7 , refl))
              ∣ g ∘∙ degree 22 3 ∣₂ (1π' 23)
              (cong ∣_∣₂ (sym (∘∙-assoc middle g (degree 22 3)) ∙ cong (_∘∙ degree 22 3) v)
                ∙ SphereDual.period 18 22 3 b bottom (source-degree 19 3 b ∙ p)
                ∙ sym (cong ∣_∣₂ (snd (post∘∙ _ middle))))) ,
          λ e → Left.nonzero (Dual.homogeneous (S₊∙ 19)) b nz
            (sym (cong ∣_∣₂ v) ∙ cong (ST.map (middle ∘∙_)) e ∙ cong ∣_∣₂ (snd (post∘∙ _ middle)))

        zero : Test.image (1π' 24) ≡ R.evaluate (1π' 24)
        zero = Output.zero-image (Dual.homogeneous (S₊∙ 23))
          ∙ sym (cong Test.Out.classes (cong ∣_∣₂ (snd (post∘∙ (S₊∙ 24) top)))
            ∙ cong ∣_∣₂ (Pair.Zero.exchange-zero (S₊∙ 23) (S₊∙ 23)))

        reverse : Zero b d α → Zero f d' g
        reverse z = T.rec T.squash₁ (λ { (y , m , q) → subst R.Opposite.Member
          (SphereDual.faithful (top ∘∙_) (SphereDual.maps-connected 12 21 24 (0 , refl))
            y (1π' 24) (Test.Out.faithful (ST.map (top ∘∙_) y) (ST.map (top ∘∙_) (1π' 24))
              (sym q ∙ zero))) m })
          (R.reverse (sym (cong ∣_∣₂ v))
            (cong ∣_∣₂ (SphereDual.Degree.commute W 18 15 3 middle)) (sym (cong ∣_∣₂ u))
            (SphereDual.lifts 15 18 23 (7 , refl)) (SphereDual.lifts 12 21 16 (8 , refl)) (1π' 24) z)

    abstract
      exclude : ¬ Zero b d α
      exclude z = T.rec2 isProp⊥ (λ { (f , u) (g , v) →
        let module L = Lifted f g u v in E.live f g L.first L.second (L.reverse z) })
        (isConnectedSuc→isSurjection (SphereDual.maps-connected 12 21 16 (8 , refl)) (Dual.pre α ∘∙ middle))
        (isConnectedSuc→isSurjection (SphereDual.maps-connected 15 18 23 (7 , refl)) (Dual.pre b ∘∙ bottom))

abstract
  live : (b : S₊∙ 20 →∙ S₊∙ 13) → pos 3 ℤ[ π'Gr 19 (S₊∙ 13) ]· ∣ b ∣₂ ≡ 1π' 20 →
    ¬ (∣ b ∣₂ ≡ 1π' 20) → ¬ Toda.Bracket.Member b (degree 19 3) (α₁ 15) (1π' 24)
  live = At.exclude
