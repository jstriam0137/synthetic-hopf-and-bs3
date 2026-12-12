{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SuspendedFactorDouble where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; toSusp)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (Group; GroupStr)

SquareZero : Group ℓ-zero → Type₀
SquareZero G = (x : fst G) → GroupStr._·_ (snd G) x x ≡ GroupStr.1g (snd G)

module Composition (F : Pointed₀) (τ : S₊∙ 5 →∙ S₊∙ 3) where
  -- Pointed precomposition with Στ. Both suspension basepoints are north.
  pre : (S₊∙ 4 →∙ F) → S₊∙ 6 →∙ F
  pre f = (λ x → fst f (suspFun (fst τ) x)) , snd f

  private
    natural : (x : S₊ 5) → cong (suspFun (fst τ)) (toSusp (S₊∙ 5) x)
                          ≡ toSusp (S₊∙ 3) (fst τ x)
    natural x = cong-∙ (suspFun (fst τ)) (merid x) (sym (merid (pt (S₊∙ 5))))
              ∙ cong (λ z → merid (fst τ x) ∙ sym (merid z)) (snd τ)

    loop-part : (f : S₊∙ 4 →∙ F) (x : S₊ 5) →
      (sym (snd f) ∙∙ cong (fst f) (toSusp (S₊∙ 3) (fst τ x)) ∙∙ snd f)
      ≡ (sym (snd f) ∙∙ cong (fst (pre f)) (toSusp (S₊∙ 5) x) ∙∙ snd f)
    loop-part f x = cong (λ p → sym (snd f) ∙∙ cong (fst f) p ∙∙ snd f) (sym (natural x))

  pre-product : (f g : S₊∙ 4 →∙ F) → pre (∙Π f g) ≡ ∙Π (pre f) (pre g)
  pre-product f g k .fst north = pt F
  pre-product f g k .fst south = pt F
  pre-product f g k .fst (merid x i) = cong₂ _∙_ (loop-part f x) (loop-part g x) k i
  pre-product f g k .snd = refl

  double-composite : SquareZero (π'Gr 3 F) → (f : S₊∙ 4 →∙ F)
       → ·π' 5 ST.∣ pre f ∣₂ ST.∣ pre f ∣₂ ≡ 1π' 6
  double-composite exponent f =
    cong ST.∣_∣₂ (sym (pre-product f f))
    ∙ cong (ST.map pre) (exponent ST.∣ f ∣₂)
