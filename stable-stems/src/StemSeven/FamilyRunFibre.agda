{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FamilyRunFibre where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Equiv
open import Cubical.HITs.Susp using (north)
open import Cubical.HITs.Join using (join; inl; inr; push)
import Cubical.HITs.PropositionalTruncation as T
open import Hopf.Homotopy.SphericalHopfFromTranslations using (positiveSpherePaths)
open import StemSeven.Projection using (SphereFibre)
open import StemSeven.FamilyRunCore
open import StemSeven.FamilyRunPushout using (along; module Build)

private
  module On (m : Raw) (u : Unital m) where
    module B = Build e (positiveSpherePaths 6 e) m (fst u) (snd u)
    agree : (w : join X X) → B.direct w ≡ direct m w
    agree (inl _) = refl
    agree (inr _) = refl
    agree (push x y i) = refl

    abstract
      chart : fiber (direct m) north ≃ X
      chart = subst (λ p → fiber p north ≃ X) (funExt agree) B.chart

abstract
  sphere : (o : Orientation) → (m : Raw) → Unital m → SphereFibre (hopf o m)
  sphere o m u = T.∣ compEquiv (along (fst o) (direct m) north) (On.chart m u) ∣₁

