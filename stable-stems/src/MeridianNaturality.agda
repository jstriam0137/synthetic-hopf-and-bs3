{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MeridianNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Transport

private
  diag : ∀ {ℓ} {A : Type ℓ} (s : I → I → A) →
    Path (s i0 i0 ≡ s i1 i1) (λ i → s i i) ((λ i → s i i0) ∙ (λ i → s i1 i))
  diag s k i = outS (hcomp-unique
    (λ j → λ { (i = i0) → s i0 i0 ; (i = i1) → s i1 j })
    (inS (s i i0)) (λ j → inS (s i (i ∧ j)))) (~ k)

  module Along {ℓ ℓ' : Level} {T : Type ℓ} (F : T → Type ℓ')
    (f : (t : T) → F t → F t) {a b : T} (p : a ≡ b) (x : F a) where

    natural : subst F p (f a x) ≡ f b (subst F p x)
    natural = J (λ c q → subst F q (f a x) ≡ f c (subst F q x))
      (transportRefl (f a x) ∙ cong (f a) (sym (transportRefl x))) p

    via : subst F p (f a x) ≡ f b (subst F p x)
    via i = transp (λ k → F (p (i ∨ k))) i (f (p i) (subst-filler F p x i))

  natural-via : ∀ {ℓ ℓ'} {T : Type ℓ} (F : T → Type ℓ')
    (f : (t : T) → F t → F t) {a b : T} (p : a ≡ b) (x : F a) →
    Along.natural F f p x ≡ Along.via F f p x
  natural-via F f {a} p x = J (λ b q → Along.natural F f q x ≡ Along.via F f q x)
    (JRefl (λ c q → subst F q (f a x) ≡ f c (subst F q x))
      (transportRefl (f a x) ∙ cong (f a) (sym (transportRefl x)))
      ∙ sym (diag (λ i j → transportRefl (f a (transportRefl x (~ j))) i))) p

module At {ℓ : Level} {A B : Type ℓ} (e : A ≃ B)
  (f : (i : I) → ua e i → ua e i) (x : A) where

  raw : fst e (f i0 x) ≡ f i1 (transport (ua e) x)
  raw i = ua-unglue e i (f i (transport-filler (ua e) x i))
  action : fst e (f i0 x) ≡ f i1 (fst e x)
  action i = ua-unglue e i (f i (ua-gluePt e i x))
  via : transport (ua e) (f i0 x) ≡ f i1 (transport (ua e) x)
  via i = transp (λ k → ua e (i ∨ k)) i (f i (transport-filler (ua e) x i))
  private
    d : fst e (f i0 x) ≡ transport (ua e) (f i0 x)
    d i = ua-unglue e i (transport-filler (ua e) (f i0 x) i)
    edge : Square d refl refl (uaβ e (f i0 x))
    edge j i = ua-unglue e i (transport-filler-ua e (f i0 x) j i)
    side : Square raw via d refl
    side j i = ua-unglue e (i ∨ j) (transp (λ k → ua e (i ∨ (k ∧ j))) (i ∨ ~ j)
      (f i (transport-filler (ua e) x i)))
    tip : Square raw action refl (cong (f i1) (uaβ e x))
    tip j i = ua-unglue e i (f i (transport-filler-ua e x j i))

    d-path : d ≡ sym (uaβ e (f i0 x))
    d-path = sym (compPathr-cancel (sym (uaβ e (f i0 x))) d)
      ∙ cong (_∙ sym (uaβ e (f i0 x))) (sym (Square→compPath edge) ∙ sym (rUnit _))
      ∙ sym (lUnit _)

  abstract
    compute : sym (uaβ e (f i0 x)) ∙ via ∙ cong (f i1) (uaβ e x) ≡ action
    compute = assoc _ _ _
      ∙ cong (_∙ cong (f i1) (uaβ e x))
        (cong (_∙ via) (sym d-path) ∙ Square→compPath side ∙ sym (rUnit _))
      ∙ sym (Square→compPath tip) ∙ sym (lUnit _)

reduce : ∀ {ℓ ℓ'} {T : Type ℓ} (F : T → Type ℓ')
  (f : (t : T) → F t → F t) {a b : T} (p : a ≡ b) (x : F a) →
  Along.natural F f p x ≡ Along.via F f p x
reduce = natural-via
