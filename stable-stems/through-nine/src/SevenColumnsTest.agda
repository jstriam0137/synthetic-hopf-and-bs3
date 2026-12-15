{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenColumnsTest where

-- The external product on pairs of letters detects an integral class
-- in twice the dimension of a letter.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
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
import JamesWordClasses
open JamesWordClasses.At 4 using (Words)
open import SevenRestriction using (encode)

connected : isConnected 2 Words
connected = subst (isConnected 2) (isoToPath (equivToIso encode))
  (isConnectedSubtr 2 5 (isConnectedPath 7 (sphereConnected 7) _ _))

private
  X = S₊∙ 6
  module Read (n : ℕ) (gysin : coHomK n ≃ (X →∙ coHomK-ptd (6 + n))) where
    Y = coHomK-ptd (6 + n)
    R : typ Y → Type₀
    R y = X →∙ (typ Y , y)
    slide : (y : typ Y) → R y ≃ coHomK n
    slide y = compEquiv (pathToEquiv (cong (X →∙_) (sym (isHomogeneousKn (6 + n) y))))
      (invEquiv gysin)

    prefix : (f : Words → typ Y) (w : Words) → R (f w)
    prefix f w = (λ x → f (x J.∷ w)) , sym (cong f (J.unit w))

    derive : (Words → typ Y) → Words → coHomK n
    derive f w = fst (slide (f w)) (prefix f w)

    same : (f g : Words → typ Y) (w : Words) →
      ((x : S₊ 6) → f (x J.∷ w) ≡ g (x J.∷ w)) → derive f w ≡ derive g w
    same f g w p = sym (forget (f w) (prefix f w)) ∙ cong read (funExt p)
      ∙ forget (g w) (prefix g w)
      where
      read : (S₊ 6 → typ Y) → coHomK n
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
      (fst (isConnectedPath 1 (isConnectedSubtr' (5 + n) 2 (isConnectedKn (5 + n))) (f J.[]) (g J.[]))))
      (Iso.fun S.PathIdTrunc₀Iso e)

  abstract
    c₀ : coHomK 0 ≃ (X →∙ coHomK-ptd 6)
    c₀ = fst (cup 6 0)
    c₆ : coHomK 6 ≃ (X →∙ coHomK-ptd 12)
    c₆ = fst (cup 6 6)
  module First = Read 0 c₀
  module Second = Read 6 c₆

  one : (f g : Words → coHomK 6) → ((x : S₊ 6) → f (x J.∷ J.[]) ≡ g (x J.∷ J.[])) →
    S.∣ f ∣₂ ≡ S.∣ g ∣₂
  one f g q = First.injective f g (cong S.∣_∣₂
    (funExt λ w → sym (at f w) ∙ First.same f g J.[] q ∙ at g w))
    where
    at : (a : Words → coHomK 6) (w : Words) → First.derive a J.[] ≡ First.derive a w
    at a w = cong (Tr.rec isSetℤ (First.derive a))
      (isContr→isProp connected Tr.∣ J.[] ∣ₕ Tr.∣ w ∣ₕ)

abstract
  two : (f g : Words → coHomK 12) →
    ((x y : S₊ 6) → f (x J.∷ y J.∷ J.[]) ≡ g (x J.∷ y J.∷ J.[])) →
    S.∣ f ∣₂ ≡ S.∣ g ∣₂
  two f g q = Second.injective f g (one (Second.derive f) (Second.derive g)
    (λ y → Second.same f g (y J.∷ J.[]) (λ x → q x y)))
