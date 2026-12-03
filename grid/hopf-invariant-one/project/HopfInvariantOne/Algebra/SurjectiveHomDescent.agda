{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.SurjectiveHomDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; isInKer; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import Cubical.HITs.PropositionalTruncation as PT

module At {ℓ : Level} {A B C : AbGroup ℓ} (d : AbGroupHom A B) (onto : isSurjective d) (f : AbGroupHom A C)
  (kills : (x : A .fst) → isInKer d x → isInKer f x) where
  private
    module A = AbGroupStr (A .snd)
    module B = AbGroupStr (B .snd)
    module C = AbGroupStr (C .snd)
    module G = GroupTheory (AbGroup→Group C)
    diff : ∀ {X Y : AbGroup ℓ} (g : AbGroupHom X Y) (x y : X .fst) →
      g .fst (AbGroupStr._-_ (X .snd) x y) ≡ AbGroupStr._-_ (Y .snd) (g .fst x) (g .fst y)
    diff {X} {Y} g x y = IsGroupHom.pres· (g .snd) x (AbGroupStr.-_ (X .snd) y)
      ∙ cong (AbGroupStr._+_ (Y .snd) (g .fst x)) (IsGroupHom.presinv (g .snd) y)
    same : (x y : A .fst) → d .fst x ≡ d .fst y → f .fst x ≡ f .fst y
    same x y eq = G.invUniqueL (sym (diff {A} {C} f x y) ∙ kills (x A.- y)
      (diff {A} {B} d x y ∙ cong (λ v → v B.- d .fst y) eq ∙ B.+InvR _)) ∙ G.invInv _
    Fib : B .fst → Type ℓ
    Fib y = Σ[ x ∈ A .fst ] d .fst x ≡ y
    val : (y : B .fst) → PT.∥ Fib y ∥₁ → C .fst
    val y = PT.rec→Set C.is-set (λ z → f .fst (z .fst))
      (λ u v → same (u .fst) (v .fst) (u .snd ∙ sym (v .snd)))
    value : B .fst → C .fst
    value y = val y (onto y)
  computes : (x : A .fst) → value (d .fst x) ≡ f .fst x
  computes x = cong (val (d .fst x)) (PT.squash₁ (onto (d .fst x)) PT.∣ x , refl ∣₁)
  descend : AbGroupHom B C
  descend .fst = value
  descend .snd = makeIsGroupHom λ y z → PT.rec2 (C.is-set _ _) (λ { (a , p) (b , q) →
    cong value (sym (cong₂ B._+_ p q) ∙ sym (IsGroupHom.pres· (d .snd) a b)) ∙ computes (a A.+ b) ∙ IsGroupHom.pres· (f .snd) a b
    ∙ cong₂ C._+_ (sym (computes a) ∙ cong value p) (sym (computes b) ∙ cong value q) }) (onto y) (onto z)
