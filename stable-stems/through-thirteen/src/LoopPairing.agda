{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module LoopPairing where

-- Pairings on the bottom sphere give actual functions on the
-- full loop space. The order of letters is reversed by transport
-- along the concatenation, so feed the opposite pairing to James.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence using (uaβ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Transport
open import Cubical.HITs.Susp using (Susp∙; merid; toSusp)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.James.Base as J
import Cubical.HITs.James.LoopSuspEquiv as L
import OrderedJamesPairs as P

module On (X : Pointed₀) (c : isConnected 2 (typ X)) where
  Y = Ω (Susp∙ (typ X))
  σ = toSusp X
  code = L.Code X c
  letters : typ Y → J.James X
  letters p = subst code p J.[]

  abstract
    append : (x : typ X) (w : J.James X) → subst code (σ x) w ≡ x J.∷ w
    append x w = substComposite code (merid x) (sym (merid (pt X))) w
      ∙ cong (subst code (sym (merid (pt X))))
        (uaβ (_ , L.isEquiv∷ X c x) w ∙ J.unit (x J.∷ w)
          ∙ sym (uaβ (_ , L.isEquiv∷ X c (pt X)) (x J.∷ w)))
      ∙ transport⁻Transport (cong code (merid (pt X))) _

    two : (x y : typ X) → letters (σ x ∙ σ y) ≡ y J.∷ x J.∷ J.[]
    two x y = substComposite code (σ x) (σ y) J.[]
      ∙ append y (letters (σ x)) ∙ cong (y J.∷_) (append x J.[])

  module With (Z : Pointed₀) (A : Type₀) (e : Iso A (typ (Ω Z)))
    (f : typ X → typ X → A)
    (l : (y : typ X) → Iso.fun e (f (pt X) y) ≡ refl)
    (r : (x : typ X) → Iso.fun e (f x (pt X)) ≡ refl) where
    module H = P.Pairs X Z (λ y x → Iso.fun e (f x y)) l r
    abstract
      read : typ Y → A
      read p = Iso.inv e (H.all-pairs (letters p))

      on-two : (x y : typ X) → read (σ x ∙ σ y) ≡ f x y
      on-two x y = cong (Iso.inv e) (cong H.all-pairs (two x y) ∙ H.two-law y x)
        ∙ Iso.ret e (f x y)
