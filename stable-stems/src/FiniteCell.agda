{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiniteCell where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; retEq; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)

zero : Fin 240
zero = 0 , tt

module On (X : Type₀) (base : X) (e : Fin 240 ≃ ST.∥ X ∥₂) (origin : fst e zero ≡ ST.∣ base ∣₂) where
  abstract
    number : X → Fin 240
    number x = invEq e ST.∣ x ∣₂

    measure : (x : X) → x ≡ base → number x ≡ zero
    measure x p = cong (invEq e) (cong ST.∣_∣₂ p ∙ sym origin) ∙ retEq e zero

    recover : (x : X) → number x ≡ zero → T.∥ x ≡ base ∥₁
    recover x p = Iso.fun ST.PathIdTrunc₀Iso
      (sym (secEq e ST.∣ x ∣₂) ∙ cong (fst e) p ∙ origin)

    coordinates : (x : X) → fst e (number x) ≡ ST.∣ x ∣₂
    coordinates x = secEq e ST.∣ x ∣₂

choose : (W : Type₀) (a b : Fin 240) → W ≃ ((¬ a ≡ zero) × (¬ b ≡ zero)) → Dec W
choose W a b e with discreteFin {240} a zero | discreteFin {240} b zero
... | yes p | _ = no (λ h → fst (fst e h) p)
... | no _ | yes q = no (λ h → snd (fst e h) q)
... | no p | no q = yes (invEq e (p , q))
