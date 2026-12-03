{-# OPTIONS --safe --cubical #-}

module HopfInvariantOne.Comparison.ShortExact where

-- The descending surjectivity chase and short-exact comparison used in
-- audit C.3.  The hypotheses expose exactly the needed exactness halves.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.HITs.PropositionalTruncation as PT

open IsGroupHom

module Diagram {ℓ : Level}
  (A B C A′ B′ C′ : AbGroup ℓ)
  (i : AbGroupHom A B) (p : AbGroupHom B C)
  (i′ : AbGroupHom A′ B′) (p′ : AbGroupHom B′ C′)
  (f : AbGroupHom A A′) (g : AbGroupHom B B′) (h : AbGroupHom C C′)
  (left-square : (x : A .fst) → g .fst (i .fst x) ≡ i′ .fst (f .fst x))
  (right-square : (y : B .fst) → p′ .fst (g .fst y) ≡ h .fst (p .fst y))
  where

  private
    module A = AbGroupStr (A .snd)
    module B = AbGroupStr (B .snd)
    module C = AbGroupStr (C .snd)
    module A′ = AbGroupStr (A′ .snd)
    module B′ = AbGroupStr (B′ .snd)
    module C′ = AbGroupStr (C′ .snd)

  -- Used for E_s(incoming) -> Z_s -> E_(s+1) -> 0.
  -- No injectivity of g, and no splitting of either row, is assumed.
  surjective-middle : isSurjective p
    → ((y′ : B′ .fst) → isInKer p′ y′ → isInIm i′ y′)
    → isSurjective f → isSurjective h → isSurjective g
  surjective-middle p-surj target-exact f-surj h-surj y′ =
    PT.rec squash₁ lift-right (h-surj (p′ .fst y′))
    where
    lift-right : Σ[ z ∈ C .fst ] h .fst z ≡ p′ .fst y′ → isInIm g y′
    lift-right (z , hz=py′) = PT.rec squash₁ lift-source (p-surj z)
      where
      lift-source : Σ[ y ∈ B .fst ] p .fst y ≡ z → isInIm g y′
      lift-source (y , py=z) =
        PT.rec squash₁ lift-boundary (target-exact difference difference-zero)
        where
        pgy=py′ : p′ .fst (g .fst y) ≡ p′ .fst y′
        pgy=py′ = right-square y ∙ cong (h .fst) py=z ∙ hz=py′

        difference : B′ .fst
        difference = B′._+_ y′ (B′.-_ (g .fst y))

        difference-zero : isInKer p′ difference
        difference-zero =
          p′ .snd .pres· y′ (B′.-_ (g .fst y))
          ∙ cong (C′._+_ (p′ .fst y′)) (p′ .snd .presinv (g .fst y))
          ∙ cong (λ z′ → C′._+_ (p′ .fst y′) (C′.-_ z′)) pgy=py′
          ∙ C′.+InvR (p′ .fst y′)

        difference-cancels : B′._+_ difference (g .fst y) ≡ y′
        difference-cancels =
          sym (B′.+Assoc y′ (B′.-_ (g .fst y)) (g .fst y))
          ∙ cong (B′._+_ y′) (B′.+InvL (g .fst y))
          ∙ B′.+IdR y′

        lift-boundary : Σ[ x′ ∈ A′ .fst ] i′ .fst x′ ≡ difference
          → isInIm g y′
        lift-boundary (x′ , ix′=difference) = PT.rec squash₁ lift-left (f-surj x′)
          where
          lift-left : Σ[ x ∈ A .fst ] f .fst x ≡ x′ → isInIm g y′
          lift-left (x , fx=x′) =
            ∣ B._+_ (i .fst x) y
            , (g .snd .pres· (i .fst x) y
              ∙ cong (λ z′ → B′._+_ z′ (g .fst y))
                  (left-square x ∙ cong (i′ .fst) fx=x′ ∙ ix′=difference)
              ∙ difference-cancels) ∣₁

  injective-middle :
    ((y : B .fst) → isInKer p y → isInIm i y)
    → isInjective i′ → isInjective f → isInjective h → isInjective g
  injective-middle source-exact i′-inj f-inj h-inj y gy=0 =
    PT.rec (B.is-set _ _) lift-source (source-exact y py=0)
    where
    py=0 : isInKer p y
    py=0 = h-inj (p .fst y)
      (sym (right-square y) ∙ cong (p′ .fst) gy=0 ∙ p′ .snd .pres1)

    lift-source : Σ[ x ∈ A .fst ] i .fst x ≡ y → y ≡ B.0g
    lift-source (x , ix=y) =
      sym ix=y ∙ cong (i .fst) x=0 ∙ i .snd .pres1
      where
      x=0 : x ≡ A.0g
      x=0 = f-inj x (i′-inj (f .fst x)
        (sym (left-square x) ∙ cong (g .fst) ix=y ∙ gy=0))

  short-five-lemma : isSurjective p
    → ((y : B .fst) → isInKer p y → isInIm i y)
    → ((y′ : B′ .fst) → isInKer p′ y′ → isInIm i′ y′)
    → isInjective i′
    → isInjective f → isSurjective f
    → isInjective h → isSurjective h
    → AbGroupEquiv B B′
  short-five-lemma p-surj source-exact target-exact i′-inj f-inj f-surj h-inj h-surj =
    BijectionIsoToGroupEquiv
      (bijIso g
        (injective-middle source-exact i′-inj f-inj h-inj)
        (surjective-middle p-surj target-exact f-surj h-surj))
