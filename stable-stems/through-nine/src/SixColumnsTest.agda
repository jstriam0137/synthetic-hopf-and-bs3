{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixColumnsTest where

-- A class in degree 5k is determined by words of length k. Take
-- one letter off at a time by the pointed cup equivalence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToPath)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Int.Properties using (isSetℤ)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.James.Base as J
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr; isConnectedSubtr')
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.ZCohomology.Properties using (isHomogeneousKn; isConnectedKn)
open import DividedCoordinates using (cup)
open import SixColumnsWords using (Words; Three; word₃)
open import SixRestriction using (encode)

connected : isConnected 2 Words
connected = subst (isConnected 2) (isoToPath (equivToIso encode))
  (isConnectedSubtr 2 4 (isConnectedPath 6 (sphereConnected 6) _ _))

private
  X = S₊∙ 5
  module Read (n : ℕ) (gysin : coHomK n ≃ (X →∙ coHomK-ptd (5 + n))) where
    Y = coHomK-ptd (5 + n)
    R : typ Y → Type₀
    R y = X →∙ (typ Y , y)
    slide : (y : typ Y) → R y ≃ coHomK n
    slide y = compEquiv (pathToEquiv (cong (X →∙_) (sym (isHomogeneousKn (5 + n) y))))
      (invEquiv gysin)

    prefix : (f : Words → typ Y) (w : Words) → R (f w)
    prefix f w = (λ x → f (x J.∷ w)) , sym (cong f (J.unit w))

    derive : (Words → typ Y) → Words → coHomK n
    derive f w = fst (slide (f w)) (prefix f w)

    same : (f g : Words → typ Y) (w : Words) →
      ((x : S₊ 5) → f (x J.∷ w) ≡ g (x J.∷ w)) → derive f w ≡ derive g w
    same f g w p = sym (forget (f w) (prefix f w)) ∙ cong read (funExt p)
      ∙ forget (g w) (prefix g w)
      where
      read : (S₊ 5 → typ Y) → coHomK n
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
      (fst (isConnectedPath 1 (isConnectedSubtr' (4 + n) 2 (isConnectedKn (4 + n))) (f J.[]) (g J.[]))))
      (Iso.fun S.PathIdTrunc₀Iso e)

  abstract
    c₀ : coHomK 0 ≃ (X →∙ coHomK-ptd 5)
    c₀ = fst (cup 5 0)
    c₅ : coHomK 5 ≃ (X →∙ coHomK-ptd 10)
    c₅ = fst (cup 5 5)
    c₁₀ : coHomK 10 ≃ (X →∙ coHomK-ptd 15)
    c₁₀ = fst (cup 5 10)
  module First = Read 0 c₀
  module Second = Read 5 c₅
  module Third = Read 10 c₁₀

  one : (f g : Words → coHomK 5) → ((x : S₊ 5) → f (x J.∷ J.[]) ≡ g (x J.∷ J.[])) →
    S.∣ f ∣₂ ≡ S.∣ g ∣₂
  one f g q = First.injective f g (cong S.∣_∣₂
    (funExt λ w → sym (at f w) ∙ First.same f g J.[] q ∙ at g w))
    where
    at : (a : Words → coHomK 5) (w : Words) → First.derive a J.[] ≡ First.derive a w
    at a w = cong (Tr.rec isSetℤ (First.derive a))
      (isContr→isProp connected Tr.∣ J.[] ∣ₕ Tr.∣ w ∣ₕ)

abstract
  two : (f g : Words → coHomK 10) →
    ((x y : S₊ 5) → f (x J.∷ y J.∷ J.[]) ≡ g (x J.∷ y J.∷ J.[])) →
    S.∣ f ∣₂ ≡ S.∣ g ∣₂
  two f g q = Second.injective f g (one (Second.derive f) (Second.derive g)
    (λ y → Second.same f g (y J.∷ J.[]) (λ x → q x y)))

  three : (f g : Words → coHomK 15) →
    S.∣ f ∘ word₃ ∣₂ ≡ S.∣ g ∘ word₃ ∣₂ → S.∣ f ∣₂ ≡ S.∣ g ∣₂
  three f g q = T.rec (S.squash₂ _ _) (λ p → Third.injective f g
    (two (Third.derive f) (Third.derive g)
      (λ y z → Third.same f g (y J.∷ z J.∷ J.[]) (λ x → funExt⁻ p (x , y , z)))))
    (Iso.fun S.PathIdTrunc₀Iso q)
