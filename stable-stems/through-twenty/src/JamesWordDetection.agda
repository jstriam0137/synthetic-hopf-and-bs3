{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module JamesWordDetection where

-- Restriction to one, two or three letters detects the corresponding
-- cohomology class. Peeling off a letter is based cup adjunction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; _+_; zero; suc; module PlusBis)
open import Cubical.Data.Int.Properties using (isSetℤ)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.James.Base as J
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr; isConnectedSubtr')
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.ZCohomology.Properties using (isHomogeneousKn; isConnectedKn)
open import DividedCoordinates using (cup)
import JamesWordClasses
open PlusBis

module At (k : ℕ) where
  open JamesWordClasses.At k using (Words; Three; word₃)
  d = 2 + k
  m = d +' d

  private
    high : (n : ℕ) → isConnected 2 (coHomK (d +' n))
    high zero = isConnectedSubtr' (suc k) 2 (isConnectedKn (suc k))
    high (suc n) = isConnectedSubtr' (suc (suc k + n)) 2 (isConnectedKn (suc (suc k + n)))

    X = S₊∙ d
    module Read (n : ℕ) (gysin : coHomK n ≃ (X →∙ coHomK-ptd (d +' n))) where
      Y = coHomK-ptd (d +' n)
      R : typ Y → Type₀
      R y = X →∙ (typ Y , y)
      slide : (y : typ Y) → R y ≃ coHomK n
      slide y = compEquiv (pathToEquiv (cong (X →∙_) (sym (isHomogeneousKn (d +' n) y))))
        (invEquiv gysin)

      prefix : (f : Words → typ Y) (w : Words) → R (f w)
      prefix f w = (λ x → f (x J.∷ w)) , sym (cong f (J.unit w))

      derive : (Words → typ Y) → Words → coHomK n
      derive f w = fst (slide (f w)) (prefix f w)

      same : (f g : Words → typ Y) (w : Words) →
        ((x : S₊ d) → f (x J.∷ w) ≡ g (x J.∷ w)) → derive f w ≡ derive g w
      same f g w p = sym (forget (f w) (prefix f w)) ∙ cong read (funExt p)
        ∙ forget (g w) (prefix g w)
        where
        read : (S₊ d → typ Y) → coHomK n
        read u = fst (slide (u (pt X))) (u , refl)
        forget : (y : typ Y) (u : R y) → read (fst u) ≡ fst (slide y) u
        forget y (u , q) i = fst (slide (q i)) (u , λ j → q (i ∧ j))

      module Recover (f g : Words → typ Y) (q : derive f ≡ derive g) where
        step : (w : Words) (p : f w ≡ g w) → PathP (λ i → R (p i)) (prefix f w) (prefix g w)
        step w p i = hcomp (λ j → λ
          { (i = i0) → retEq (slide (f w)) (prefix f w) j
          ; (i = i1) → retEq (slide (g w)) (prefix g w) j })
          (invEq (slide (p i)) (q i w))

        go : f J.[] ≡ g J.[] → (w : Words) → f w ≡ g w
        go e J.[] = e
        go e (x J.∷ w) i = fst (step w (go e w) i) x
        go e (J.unit w j) i = snd (step w (go e w) i) (~ j)

      injective : (f g : Words → typ Y) →
        S.∣ derive f ∣₂ ≡ S.∣ derive g ∣₂ → S.∣ f ∣₂ ≡ S.∣ g ∣₂
      injective f g e = T.rec (S.squash₂ _ _) (λ q → Tr.rec (S.squash₂ _ _)
        (λ p → cong S.∣_∣₂ (funExt (Recover.go f g q p)))
        (fst (isConnectedPath 1 (high n) (f J.[]) (g J.[]))))
        (Iso.fun S.PathIdTrunc₀Iso e)

    module First = Read 0 (fst (cup d 0))
    module Second = Read d (fst (cup d d))
    module Third = Read m (fst (cup d m))

  module Connected (connected : isConnected 2 Words) where
    one : (f g : Words → coHomK d) → ((x : S₊ d) → f (x J.∷ J.[]) ≡ g (x J.∷ J.[])) →
      S.∣ f ∣₂ ≡ S.∣ g ∣₂
    one f g q = First.injective f g (cong S.∣_∣₂
      (funExt λ w → sym (at f w) ∙ First.same f g J.[] q ∙ at g w))
      where
      at : (a : Words → coHomK d) (w : Words) → First.derive a J.[] ≡ First.derive a w
      at a w = cong (Tr.rec isSetℤ (First.derive a))
        (isContr→isProp connected Tr.∣ J.[] ∣ₕ Tr.∣ w ∣ₕ)

    abstract
      two : (f g : Words → coHomK m) →
        ((x y : S₊ d) → f (x J.∷ y J.∷ J.[]) ≡ g (x J.∷ y J.∷ J.[])) →
        S.∣ f ∣₂ ≡ S.∣ g ∣₂
      two f g q = Second.injective f g (one (Second.derive f) (Second.derive g)
        (λ y → Second.same f g (y J.∷ J.[]) (λ x → q x y)))

      three : (f g : Words → coHomK (d +' m)) →
        S.∣ f ∘ word₃ ∣₂ ≡ S.∣ g ∘ word₃ ∣₂ → S.∣ f ∣₂ ≡ S.∣ g ∣₂
      three f g q = T.rec (S.squash₂ _ _) (λ p → Third.injective f g
        (two (Third.derive f) (Third.derive g)
          (λ y z → Third.same f g (y J.∷ z J.∷ J.[]) (λ x → funExt⁻ p (x , y , z)))))
        (Iso.fun S.PathIdTrunc₀Iso q)
