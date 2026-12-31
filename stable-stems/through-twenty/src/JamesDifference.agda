{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module JamesDifference where

-- A map from the James construction to a loop space is specified
-- by its value on the empty word and its change under a prefix.
-- These are equivalences of mapping spaces before truncation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv; isoToIsEquiv)
open import Cubical.Foundations.Pointed.Homogeneous using
  (isHomogeneousPath; →∙Homogeneous≡; →∙HomogeneousPathP)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathr-cancel; compPathl-cancel)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (_⌣S_; IdR⌣S; IdL⌣S)
import Cubical.HITs.James.Base as J

module On (A Z : Pointed₀) where
  Y = typ (Ω Z)
  W = J.James A
  R = A →∙ Ω Z
  D = Y × (W → R)

  diff : (W → Y) → W → R
  fst (diff f w) a = f (a J.∷ w) ∙ sym (f w)
  snd (diff f w) = cong (_∙ sym (f w)) (sym (cong f (J.unit w))) ∙ rCancel _

  read : (W → Y) → D
  read f = f J.[] , diff f

  write : D → W → Y
  write d J.[] = fst d
  write d (a J.∷ w) = fst (snd d w) a ∙ write d w
  write d (J.unit w i) = (lUnit (write d w) ∙ cong (_∙ write d w) (sym (snd (snd d w)))) i

  private
    module Recover (f : W → Y) where
      g = write (read f)
      step : (w : W) (p : g w ≡ f w) → PathP (λ i → A →∙ (Y , p i))
        ((λ a → g (a J.∷ w)) , sym (cong g (J.unit w)))
        ((λ a → f (a J.∷ w)) , sym (cong f (J.unit w)))
      step w p = →∙HomogeneousPathP {A∙ = A} {A∙' = A}
        {f∙ = (λ a → g (a J.∷ w)) , sym (cong g (J.unit w))}
        {g∙ = (λ a → f (a J.∷ w)) , sym (cong f (J.unit w))}
        refl (λ i → Y , p i) (λ z → sym (isHomogeneousPath (typ Z) refl (f w)) ∙ isHomogeneousPath (typ Z) refl z)
        (funExt λ a → cong (fst (diff f w) a ∙_) p ∙ compPathr-cancel (f w) (f (a J.∷ w)))

      go : (w : W) → g w ≡ f w
      go J.[] = refl
      go (a J.∷ w) i = fst (step w (go w) i) a
      go (J.unit w j) i = snd (step w (go w) i) (~ j)

  abstract
    good : isEquiv read
    good = isoToIsEquiv (iso read write (λ d → ≡-× refl (funExt λ w →
      →∙Homogeneous≡ (isHomogeneousPath (typ Z) refl) (funExt λ a →
        compPathr-cancel (sym (write d w)) (fst (snd d w) a))))
      λ f → funExt (Recover.go f))
