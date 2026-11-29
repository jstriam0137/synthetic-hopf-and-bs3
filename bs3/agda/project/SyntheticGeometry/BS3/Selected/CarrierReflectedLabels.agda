{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierReflectedLabels where

-- Only the actual circle of labels is a groupoid here.  This identifies
-- the selected label proof before merid; the target square and its cap
-- remain complete higher data.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierReflectedBinding as Binding
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
open import SyntheticGeometry.BS3.Selected.Circle using (Real; C-groupoid)
open import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere using (Interval)

pole : Bool → Interval
pole true = S.north
pole false = S.south

module Reading (input : Signed.Info not) (B : Type₀) (e : Real ≃ B) (k : B) where
  module R = Binding.Reading input Real B e k using (Labels; labels; reflected; module At; module G)
  module L = U.Longitude Real B e using (read)

  canonical : (b : Bool) → R.Labels (pole b)
  canonical true = cong (λ p → p ∙ refl ∙ refl)
      (congFunct L.read (refl {x = J.inl false}) refl ∙ sym (rUnit refl))
    ∙ assoc refl refl refl
  canonical false = cong (λ p → p ∙ refl ∙ refl)
      (congFunct L.read (refl {x = J.inl true}) refl ∙ sym (rUnit refl))
    ∙ assoc refl refl refl

  beta : (b : Bool) → R.labels (pole b) ≡ canonical b
  beta b = C-groupoid _ _ _ _ (R.labels (pole b)) (canonical b)

  image-beta : (b : Bool) → R.reflected (pole b)
    ≡ R.At.image-with (pole b) (R.G.At.image (pole b)) (canonical b)
  image-beta b = sym (R.At.image-exact (pole b))
    ∙ cong (R.At.image-with (pole b) (R.G.At.image (pole b))) (beta b)
