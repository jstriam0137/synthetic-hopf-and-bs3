{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module JoinConvert where

-- Put the diagonal family in small universes and identify its value
-- on the selected test, independently of any sphere charts on the family.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed using (pt)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (abs)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.Join using (join)
open import Cubical.HITs.Susp using (Susp; suspFun; suspFunComp)
open import StemSeven.ProjectiveExtension using (module CP)
open import JoinDegree using (degree)
open import JoinSource public using (r)
import JoinSource as J
open import CrossPower using (Loops; induced; bottom; natural)
import BS3Diagonal as D
import BS3Cross as X

A : D.T → Type₀
A x = join (S₊ 3) (join (S₊ 1) (D.Line x))

f : A D.o → CP.coordinates 3 D.o
f = invEq (D.four D.o) ∘ fst X.marked ∘ D.source D.o

q : CP.coordinates 3 D.o ≃ S₊ 7
q = compEquiv (D.four D.o) (compEquiv (invEquiv X.marked) J.e)

g : (n : ℕ) → X.Result n → (u : CP.HP 4) →
  Susp (A (fst u)) → Loops (CP.coordinates 3 (fst u))
g n (h , _) u z = cong (suspFun (suspFun (invEq (D.four (fst u)))))
  (h u (suspFun (D.source (fst u)) z))

private
  abstract
    mark : {ℓ : Level} {H K : Type ℓ} {B C : Type₀}
      (s : B → H) (t : K → C) (m : H → K) (n : ℕ) (u : Susp H → Loops K)
      (p : u ≡ induced n m) →
      (λ z → cong (suspFun (suspFun t)) (u (suspFun s z))) ≡ induced n (t ∘ m ∘ s)
    mark s t m n u p = funExt λ z → cong (λ h → cong (suspFun (suspFun t))
      (h (suspFun s z))) p
      ∙ natural n t (suspFun m (suspFun s z))
      ∙ cong (bottom n) (sym (funExt⁻ (suspFunComp t m) (suspFun s z))
        ∙ sym (funExt⁻ (suspFunComp (t ∘ m) s) z))

    compare : {ℓ : Level} {H K : Type ℓ} {B C : Type₀}
      (s : B → H) (t : C ≃ K) (m : H ≃ K) (w : H ≃ S₊ 7) (p : S₊ 7 → B) →
      abs (degree 7 (fst w ∘ s ∘ p)) ≡ 2 →
      abs (degree 7 ((fst w ∘ invEq m ∘ fst t) ∘ (invEq t ∘ fst m ∘ s) ∘ p)) ≡ 2
    compare s t m w p h = cong (λ k → abs (degree 7 k)) (funExt λ y →
      cong (fst w) (cong (invEq m) (secEq t (fst m (s (p y)))) ∙ retEq m (s (p y)))) ∙ h

abstract
  base : (n : ℕ) (u : X.Result n) → g n u (pt (CP.HP∙ 4)) ≡ induced n f
  base n u = mark (D.source D.o) (invEq (D.four D.o)) (fst X.marked)
    n (fst u (pt (CP.HP∙ 4))) (snd u)

  two : abs (degree 7 (fst q ∘ f ∘ r)) ≡ 2
  two = compare (D.source D.o) (D.four D.o) X.marked J.e r J.two
