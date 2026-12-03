{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.RelativeFiberValues where

-- Values in the actual fiber, not just their first projections.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import HopfInvariantOne.Geometry.RawArrowSquareNaturality using (pointed-transport-refl)
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fib

private variable ℓ : Level

path-value : {A B : Pointed ℓ} (f g : A →∙ B) (p : f ≡ g)
  (z : typ (fiber∙ f)) → Fib.ArrowPath.on-fiber f g p .fst z
    ≡ (z .fst , sym (λ i → p i .fst (z .fst)) ∙ z .snd)
path-value f g p (z , q) = J (λ g p → Fib.ArrowPath.on-fiber f g p .fst (z , q)
    ≡ (z , sym (λ i → p i .fst z) ∙ q))
  (cong (λ h → h .fst (z , q)) (pointed-transport-refl (fiber∙ f))
    ∙ ΣPathP (refl , lUnit q)) p

square-value : {A B C D : Pointed ℓ} (f : A →∙ B) (g : C →∙ D)
  (a : A →∙ C) (b : B →∙ D) (s : b ∘∙ f ≡ g ∘∙ a) (z : typ (fiber∙ f))
  → Fib.Square.on-fiber f g a b s .fst z
    ≡ (a .fst (z .fst) , sym (λ i → s i .fst (z .fst)) ∙ cong (b .fst) (z .snd) ∙ b .snd)
square-value f g a b s z = cong (Fib.pre-fiber g a .fst)
  (path-value (b ∘∙ f) (g ∘∙ a) s (Fib.post-fiber f b .fst z))
