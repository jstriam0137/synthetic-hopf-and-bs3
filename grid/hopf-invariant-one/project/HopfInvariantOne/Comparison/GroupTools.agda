{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Comparison.GroupTools where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
open import Cubical.Functions.Surjection using (isEquiv→isSurjection)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT

private
  variable
    ℓ ℓ' : Level
    A B C : Group ℓ

Bijective : {ℓ : Level} {A B : Group ℓ} → GroupHom A B → Type ℓ
Bijective f = isInjective f × isSurjective f

equiv-injective : (f : GroupHom A B) → isEquiv (f .fst) → isInjective f
equiv-injective f e = isMono→isInjective f λ {x} {y} p →
  sym (retEq (f .fst , e) x) ∙ cong (invEq (f .fst , e)) p ∙ retEq (f .fst , e) y

equiv-bijective : (f : GroupHom A B) → isEquiv (f .fst) → Bijective f
equiv-bijective f e = equiv-injective f e , isEquiv→isSurjection e

bijective-equiv : (f : GroupHom A B) → Bijective f → isEquiv (f .fst)
bijective-equiv f (inj , surj) = BijectionIsoToGroupEquiv (bijIso f inj surj) .fst .snd

contr-bijective : (f : GroupHom A B)
  → isContr (A .fst) → isContr (B .fst) → Bijective f
contr-bijective {A = A} f ca cb =
  (λ x _ → sym (ca .snd x) ∙ ca .snd (GroupStr.1g (A .snd))) ,
  (λ y → PT.∣ ca .fst , sym (cb .snd (f .fst (ca .fst))) ∙ cb .snd y ∣₁)

comp-injective : (f : GroupHom A B) (g : GroupHom B C)
  → isInjective f → isInjective g → isInjective (compGroupHom f g)
comp-injective f g fi gi x p = fi x (gi (f .fst x) p)

comp-bijective : (f : GroupHom A B) (g : GroupHom B C)
  → Bijective f → Bijective g → Bijective (compGroupHom f g)
comp-bijective f g (fi , fs) (gi , gs) =
  comp-injective f g fi gi , compSurjective f g fs gs

-- Transport is an actual homomorphism, not a separately chosen map.
castHom : {I : Type ℓ'} (G : I → AbGroup ℓ) {i j : I}
  → i ≡ j → AbGroupHom (G i) (G j)
castHom G {i} p .fst = subst (λ j → G j .fst) p
castHom G {i} p .snd = makeIsGroupHom (J
  (λ j p → (x y : G i .fst)
    → subst (λ j → G j .fst) p (AbGroupStr._+_ (G i .snd) x y)
      ≡ AbGroupStr._+_ (G j .snd)
          (subst (λ j → G j .fst) p x) (subst (λ j → G j .fst) p y))
  (λ x y → transportRefl _
    ∙ cong₂ (AbGroupStr._+_ (G i .snd)) (sym (transportRefl x)) (sym (transportRefl y))) p)

cast-bijective : {I : Type ℓ'} (G : I → AbGroup ℓ) {i j : I}
  (p : i ≡ j) → Bijective (castHom G p)
cast-bijective G p = equiv-bijective (castHom G p)
  (substEquiv (λ j → G j .fst) p .snd)

cast-natural : {I : Type ℓ'} (G H : I → AbGroup ℓ)
  (f : (i : I) → AbGroupHom (G i) (H i)) {i j : I} (p : i ≡ j)
  (x : G i .fst)
  → f j .fst (castHom G p .fst x) ≡ castHom H p .fst (f i .fst x)
cast-natural G H f {i} = J
  (λ j p → (x : G i .fst)
    → f j .fst (castHom G p .fst x) ≡ castHom H p .fst (f i .fst x))
  (λ x → cong (f i .fst) (transportRefl x) ∙ sym (transportRefl (f i .fst x)))

-- Transfer injectivity and merely witnessed surjectivity through a
-- commuting square whose horizontal arrows are specified equivalences.
module EquivalentMaps
  {A B A' B' : AbGroup ℓ}
  (f : AbGroupHom A B) (g : AbGroupHom A' B')
  (u : AbGroupEquiv A A') (v : AbGroupEquiv B B')
  (square : (x : A .fst) → g .fst (u .fst .fst x) ≡ v .fst .fst (f .fst x))
  where
  private
    uh = GroupEquiv→GroupHom u
    vh = GroupEquiv→GroupHom v
    u-inj = equiv-injective uh (u .fst .snd)
    v-inj = equiv-injective vh (v .fst .snd)

  injective-forward : isInjective f → isInjective g
  injective-forward fi x gx=0 =
    sym (secEq (u .fst) x)
    ∙ cong (u .fst .fst) pre=0 ∙ IsGroupHom.pres1 (u .snd)
    where
    pre = invEq (u .fst) x
    pre=0 : pre ≡ AbGroupStr.0g (A .snd)
    pre=0 = fi pre (v-inj (f .fst pre)
      (sym (square pre) ∙ cong (g .fst) (secEq (u .fst) x) ∙ gx=0))

  injective-backward : isInjective g → isInjective f
  injective-backward gi x fx=0 = u-inj x
    (gi (u .fst .fst x)
      (square x ∙ cong (v .fst .fst) fx=0 ∙ IsGroupHom.pres1 (v .snd)))

  surjective-forward : isSurjective f → isSurjective g
  surjective-forward fs y = PT.map
    (λ (x , fx) → u .fst .fst x ,
      square x ∙ cong (v .fst .fst) fx ∙ secEq (v .fst) y)
    (fs (invEq (v .fst) y))

  surjective-backward : isSurjective g → isSurjective f
  surjective-backward gs y = PT.map
    (λ (x , gx) → invEq (u .fst) x ,
      isInjective→isMono vh v-inj
        (sym (square (invEq (u .fst) x))
          ∙ cong (g .fst) (secEq (u .fst) x) ∙ gx))
    (gs (v .fst .fst y))

  bijective-forward : Bijective f → Bijective g
  bijective-forward (fi , fs) = injective-forward fi , surjective-forward fs

  bijective-backward : Bijective g → Bijective f
  bijective-backward (gi , gs) = injective-backward gi , surjective-backward gs
