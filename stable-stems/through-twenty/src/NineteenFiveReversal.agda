{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenFiveReversal where

-- Reverse a bracket of type ⟨stem 15, 8, stem 3⟩ by pairing with
-- S¹¹⁰. The even exchange sign preserves membership in the image.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ) renaming (_·_ to _*_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSuc→isSurjection)
open import Cubical.Homotopy.Group.Base using (1π'; π'; π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import SuspensionComposition using (iterate; raise)
open import ThreeByThree using (Period)
open import Cubical.Data.Unit using (tt)
import EvenExchange
import ReversedImage
import NineteenHighFive as HighFive
import HigherStems.Toda as Toda
import TodaReversal
import SphereDual
open IsGroupHom

F = S₊∙ 49 →∙ S₊∙ 46
G = S₊∙ 64 →∙ S₊∙ 49
P = π'Gr 48 (S₊∙ 46)
Q = π'Gr 63 (S₊∙ 49)
X = HighFive.X

private
  W = S₊∙ 110
  d = degree 60 8
  d' = degree 48 8
  module Dual = TodaReversal.Dual W using (homogeneous; pre)
  bottom = SphereDual.Sphere.chart 63 46
  middle = SphereDual.Sphere.chart 48 61
  top = SphereDual.Sphere.chart 45 64
  module Swap = EvenExchange.At 63 tt W using (reverse)
  module Compare = ReversedImage.At 63 bottom top using (module With)
  module Recover = Compare.With (Dual.homogeneous (S₊∙ 63))
    (SphereDual.maps-connected 63 44 64 (62 , refl)) (SphereDual.maps-connected 45 62 65 (25 , refl))
    Swap.reverse using (reflect)

module Under (Goal : fst X → Type₀) (prop : (x : fst X) → isProp (Goal x))
  (pre : (h : S₊∙ 64 →∙ S₊∙ 64) (x : fst X) → Goal x →
    Goal (ST.map (_∘∙ suspFun∙ (fst h)) x))
  (inverse : (x : fst X) → Goal x → Goal (GroupStr.inv (snd X) x))
  (from-five : (f : F) (g : G) → Period 8 P ∣ f ∣₂ → Period 8 Q ∣ g ∣₂ →
      (x : fst X) → Toda.Bracket.Member f d' g x → Goal x) where
  module At (b : S₊∙ 61 →∙ S₊∙ 46) (α : S₊∙ 64 →∙ S₊∙ 61)
    (p : pos 8 ℤ[ π'Gr 60 (S₊∙ 46) ]· ∣ b ∣₂ ≡ 1π' 61)
    (q : pos 8 ℤ[ π'Gr 63 (S₊∙ 61) ]· ∣ α ∣₂ ≡ 1π' 64) where
    module Triple = TodaReversal.For b d α W using (module Standard)
    module Standard = Triple.Standard (Dual.homogeneous (S₊∙ 60)) (Dual.homogeneous (S₊∙ 63))
      using (module Test)
    module Test = Standard.Test bottom using (module Realization)

    module Lifted (f : F) (g : G)
      (u : top ∘∙ f ≡ Dual.pre α ∘∙ middle)
      (v : middle ∘∙ g ≡ Dual.pre b ∘∙ bottom) where
      private module R = Test.Realization f d' g middle middle top

      abstract
        first : pos 8 ℤ[ P ]· ∣ f ∣₂ ≡ 1π' 49
        first =
          (sym (source-degree 48 8 f)
            ∙ SphereDual.faithful (top ∘∙_) (SphereDual.maps-connected 45 62 49 (41 , refl))
              ∣ f ∘∙ degree 48 8 ∣₂ (1π' 49)
              (cong ∣_∣₂ (sym (∘∙-assoc top f (degree 48 8)) ∙ cong (_∘∙ degree 48 8) u)
                ∙ SphereDual.period 62 48 8 α middle (source-degree 63 8 α ∙ q)
                ∙ sym (cong ∣_∣₂ (snd (post∘∙ _ top)))))

        second : pos 8 ℤ[ Q ]· ∣ g ∣₂ ≡ 1π' 64
        second =
          (sym (source-degree 63 8 g)
            ∙ SphereDual.faithful (middle ∘∙_) (SphereDual.maps-connected 48 59 64 (32 , refl))
              ∣ g ∘∙ degree 63 8 ∣₂ (1π' 64)
              (cong ∣_∣₂ (sym (∘∙-assoc middle g (degree 63 8)) ∙ cong (_∘∙ degree 63 8) v)
                ∙ SphereDual.period 59 63 8 b bottom (source-degree 60 8 b ∙ p)
                ∙ sym (cong ∣_∣₂ (snd (post∘∙ _ middle)))))

        reverse : (x : fst X) → Toda.Bracket.Member b d α x → Goal x
        reverse x t = T.rec (prop x) (λ { (y , m , eq) →
          Recover.reflect Goal prop pre inverse
            x y eq (from-five f g first second y m) })
          (R.reverse (sym (cong ∣_∣₂ v))
            (cong ∣_∣₂ (SphereDual.Degree.commute W 59 48 8 middle)) (sym (cong ∣_∣₂ u))
            (SphereDual.lifts 48 59 64 (32 , refl)) (SphereDual.lifts 45 62 49 (41 , refl)) x t)

    abstract
      descend : (x : fst X) → Toda.Bracket.Member b d α x → Goal x
      descend x t = T.rec2 (prop x) (λ { (f , u) (g , v) → Lifted.reverse f g u v x t })
        (isConnectedSuc→isSurjection (SphereDual.maps-connected 45 62 49 (41 , refl)) (Dual.pre α ∘∙ middle))
        (isConnectedSuc→isSurjection (SphereDual.maps-connected 48 59 64 (32 , refl)) (Dual.pre b ∘∙ bottom))

module By = Under HighFive.Image (λ _ → T.squash₁) HighFive.pre HighFive.inverse
