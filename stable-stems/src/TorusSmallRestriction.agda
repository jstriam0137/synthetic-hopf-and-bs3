{-# OPTIONS --safe --cubical --guardedness #-}
module TorusSmallRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
import Cubical.HITs.Truncation as T
import Cubical.Functions.Fibration as Fib
import SyntheticGeometry.BS3.TorusSource as Source

BT = EM∙ ℤAbGroup 2
model : S₊ 2 → typ BT
model x = invEq (Source.torus-source .fst) T.∣ x ∣

bundle : typ BT → Type₀
bundle = fiber model

total-sphere : Σ (typ BT) bundle ≃ S₊ 2
total-sphere = invEquiv (Fib.totalEquiv model)

module At {ℓ : Level} (B : Pointed ℓ) (i : BT →∙ B)
  (spherical : fiber (i .fst) (pt B) ≃ S₊ 2)
  (coordinate : (z : fiber (i .fst) (pt B))
    → T.∣ spherical .fst z ∣ ≡ Source.torus-source .fst .fst (z .fst))
  (loops : Ω B ≃∙ S₊∙ 3) where

  private
    over : (z : fiber (i .fst) (pt B)) → model (spherical .fst z) ≡ z .fst
    over z = cong (invEq (Source.torus-source .fst)) (coordinate z)
      ∙ retEq (Source.torus-source .fst) (z .fst)

  restrict : (u : typ BT) → bundle u ≃ (i .fst u ≡ pt B)
  restrict u = compEquiv (invEquiv (Σ-cong-equiv-fst {B = λ s → model s ≡ u} spherical))
    (compEquiv (Σ-cong-equiv-snd (λ z → substEquiv (λ a → a ≡ u) (over z)))
      (Fib.fiberEquiv (λ x → i .fst x ≡ pt B) u))

  origin : bundle (pt BT) ≃ S₊ 3
  origin = compEquiv (restrict (pt BT))
    (compEquiv (substEquiv (λ y → y ≡ pt B) (i .snd)) (loops .fst))
