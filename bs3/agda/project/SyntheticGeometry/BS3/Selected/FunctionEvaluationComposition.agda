{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.FunctionEvaluationComposition where

-- The literal congFunct for evaluation is the identity-map composition
-- witness on the two component paths. Its contraction takes place in
-- the whole composite-edge-and-filler space, not a fixed square fiber.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.FunctorialConcatenation as F

component : ∀ {ℓA ℓB} {A : Type ℓA} {B : A → Type ℓB}
  {f g h : (a : A) → B a} (p : f ≡ g) (q : g ≡ h) (a : A)
  → congFunct (λ u → u a) p q ≡ refl
component p q a = cong (cong fst)
  (isContr→isProp (isContr→isContrPath (F.contractible pa qa) _ _)
    (F.functor (λ x → x) pa qa) refl)
  where
  pa = cong (λ u → u a) p
  qa = cong (λ u → u a) q

prefix : ∀ {ℓA ℓB} {A : Type ℓA} {B : A → Type ℓB}
  {f g h : (a : A) → B a} (p : f ≡ g) (q : g ≡ h) (a : A)
  {r : f a ≡ h a} (tail : cong (λ u → u a) p ∙ cong (λ u → u a) q ≡ r)
  → congFunct (λ u → u a) p q ∙ tail ≡ tail
prefix p q a tail = cong (_∙ tail) (component p q a) ∙ sym (lUnit tail)
