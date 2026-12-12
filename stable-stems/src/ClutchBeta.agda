{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ClutchBeta where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Transport

private
  module Back {ℓ : Level} {A B : Type ℓ} (e : A ≃ B) (x : A) where
    v : x ≡ invEq e (transport refl (fst e x))
    v i = transport⁻-fillerExt (ua e) i (ua-gluePt e i x)
    goal = (secEq e (transport refl (fst e x)) ∙ transportRefl (fst e x)) ≡ cong (fst e) (sym v)

  module Base {ℓ : Level} {A : Type ℓ} (x : A) where
    e = idEquiv A
    open Back e x
    d : transport refl x ≡ x
    d i = ua-unglue e i (transport-filler (ua e) x (~ i))
    edge : Square v refl refl d
    edge k i = ua-unglue e (k ∧ i)
      (transp (λ j → ua e ((~ j ∨ k) ∧ i)) (~ i ∨ k) (ua-gluePt e i x))
    side : Square d refl (transportRefl x) refl
    side k i = ua-unglue e i (transport-filler-ua e x k (~ i))
    fix : goal
    fix = sym (lUnit _) ∙ rUnit _ ∙ Square→compPath side ∙ sym (rUnit _)
      ∙ sym (compPathl-cancel (sym v) d)
      ∙ cong (sym v ∙_) (sym (Square→compPath edge) ∙ sym (rUnit _))
      ∙ sym (rUnit _)

  change : ∀ {ℓ} {A B : Type ℓ} (e : A ≃ B) (x : A) → Back.goal e x
  change = EquivJ (λ A e → (x : A) → Back.goal e x) Base.fix

module On {ℓ ℓ' : Level} {A D : Type ℓ} (e : A ≃ D)
  (B : I → Type ℓ') (f : A → B i0) (g : D → B i1)
  (h : (a : A) → PathP B (f a) (g (fst e a))) (x : A) where

  private
    open Back e x
    push : fst e (v i1) ≡ fst e x → PathP B (f x) (g (fst e x))
    push p i = hcomp (λ j → λ { (i = i0) → f x ; (i = i1) → g (p j) }) (h (v i) i)

  abstract
    beta : PathP (λ _ → PathP B (f x) (g (fst e x)))
      (λ i → ua→ {e = e} {B = B} {f₀ = f} {f₁ = g} h i (ua-gluePt e i x)) (h x)
    beta = cong push (change e x) ∙ λ k i →
      outS (hcomp-unique
        (λ j → λ { (i = i0) → f x ; (i = i1) → g (fst e (v (~ j))) })
        (inS (h (v i) i))
        (λ j → inS (h (v (i ∧ ~ j)) i))) k
