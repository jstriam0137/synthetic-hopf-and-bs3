{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.AdditiveLoopRecognition where

-- For the finite cup comparison, translation carries the loop test
-- at zero to every component, including disconnected mapping spaces.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (isEquivCong; second-in-isEquiv-comp→isEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Homotopy.WhiteheadsLemma using (ΩEquiv→Equiv)
import Cubical.HITs.SetTruncation as ST

module At {A B : Type₀} (f : A → B) (a₀ : A)
  (source : A → A ≃ A) (origin : (a : A) → source a .fst a₀ ≡ a)
  (target : A → B ≃ B) (additive : (a x : A) → f (source a .fst x) ≡ target a .fst (f x)) where

  private
    test : (a : A) → Type₀
    test a = isEquiv {A = a ≡ a} (cong f)

  translated : test a₀ → (a : A) → test a
  translated at-zero a = subst test (origin a) (second-in-isEquiv-comp→isEquiv
    (cong (source a .fst)) (cong f) (cong (f ∘ source a .fst)) (isEquivCong (source a)) composite refl)
    where
    composite : isEquiv {A = a₀ ≡ a₀} (cong (f ∘ source a .fst))
    composite = subst (λ h → isEquiv {A = a₀ ≡ a₀} (cong h)) (sym (funExt (additive a)))
      (compEquiv (cong f , at-zero) (cong (target a .fst) , isEquivCong (target a)) .snd)

  recognizes : isEquiv (ST.map f) → test a₀ → isEquiv f
  recognizes components loops = ΩEquiv→Equiv f components λ a →
    subst isEquiv (funExt λ q → rUnit (cong f q)) (translated loops a)
