{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module JamesCommutator where

-- Act on a word by the commutator of two letters. Both axes
-- act trivially, so the pair gives one letter in dimension 2d.
-- The order is fixed by the convention for encoding loops.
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
open import Cubical.Foundations.Univalence using (uaβ)
open import Cubical.HITs.Sn using (sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed; toSusp; merid; Susp∙)
open import Cubical.Homotopy.Connected using (isConnectedSubtr')
open import Cubical.Foundations.Transport
import Cubical.HITs.James.LoopSuspEquiv as Loop
import ReducedCupFactors

module On (l : ℕ) where
  d = 3 + l
  X = S₊∙ d
  A = typ X
  o = pt X
  B = S₊∙ (d + d)
  W = J.James X
  V = J.James B
  L = typ (Ω (Susp∙ A))
  σ = toSusp X
  c = isConnectedSubtr' (2 + l) 2 (sphereConnected d)
  e = Loop.ΩΣ≃J X c

  private
    code = Loop.Code X c
    raw : A → A → L
    raw x y = sym (σ x ∙ σ y) ∙ (σ y ∙ σ x)
    fixed = snd (toSuspPointed X)

    abstract
      left : (y : A) → raw o y ≡ refl
      left y = cong₂ (λ (u v : L) → sym u ∙ v)
        (cong (_∙ σ y) fixed ∙ sym (lUnit _)) (cong (σ y ∙_) fixed ∙ sym (rUnit _)) ∙ lCancel _
      right : (x : A) → raw x o ≡ refl
      right x = cong₂ (λ (u v : L) → sym u ∙ v)
        (cong (σ x ∙_) fixed ∙ sym (rUnit _)) (cong (_∙ σ x) fixed ∙ sym (lUnit _)) ∙ lCancel _

    pair = ReducedCupFactors.For.factor (pt (Susp∙ A)) d d raw left right

    abstract
      code-step : (x : A) (w : W) → subst code (merid x) w ≡ x J.∷ w
      code-step x w = uaβ (_ , Loop.isEquiv∷ X c x) w

      prefix : (x : A) (w : W) → subst code (σ x) w ≡ x J.∷ w
      prefix x w = substComposite code (merid x) (sym (merid o)) w
        ∙ cong (subst code (sym (merid o)))
          (code-step x w ∙ J.unit (x J.∷ w) ∙ sym (code-step o _))
        ∙ transport⁻Transport (cong code (merid o)) _

      two : (x y : A) (w : W) → subst code (σ y ∙ σ x) w ≡ x J.∷ (y J.∷ w)
      two x y w = substComposite code (σ y) (σ x) w
        ∙ cong (subst code (σ x)) (prefix y w) ∙ prefix x (y J.∷ w)

  letter : (x : A) → fst e (σ x) ≡ x J.∷ J.[]
  letter x = prefix x J.[]

  act : typ B → W → W
  act z w = subst code (fst pair z) w

  abstract
    base : (w : W) → act (pt B) w ≡ w
    base w = cong (λ z → subst code z w)
      (cong (fst pair) (sym (IdR⌣S {n = d} {m = d} o)) ∙ snd pair o o ∙ left o) ∙ transportRefl w

    interchange : (x y : A) (w : W) →
      act (x ⌣S y) (y J.∷ (x J.∷ w)) ≡ x J.∷ (y J.∷ w)
    interchange x y w = cong₂ (subst code) (snd pair x y) (sym (two y x w))
      ∙ sym (substComposite code (σ x ∙ σ y) (raw x y) w)
      ∙ cong (λ z → subst code z w) (compPathl-cancel (σ x ∙ σ y) (σ y ∙ σ x))
      ∙ two x y w

  pairs : V → W
  pairs J.[] = J.[]
  pairs (z J.∷ w) = act z (pairs w)
  pairs (J.unit w i) = base (pairs w) (~ i)

  split : (A × V) → W
  split (x , w) = x J.∷ pairs w
