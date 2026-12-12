{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdRestriction where

-- Restriction along α₁ is nonzero on the bottom degree group.
-- Interchange of pointed inputs is additive, so the transposed
-- suspension unit gives an element of exact order three in the image.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThirdTargets
import ThirdStabilization as S
import StemSeven.ThirdWitness as W

private
  module Pointwise (m : ℕ) (f g : S₊∙ (suc m) →∙ A) where
    hom : isHomogeneous A
    hom = isHomogeneousPath _ _
    X = S₊∙ (suc m)
    B = A ×∙ A

    left right : X →∙ B
    left = (λ x → fst f x , refl) , (λ i → snd f i , refl)
    right = (λ x → refl , fst g x) , (λ i → refl , snd g i)
    total = ∙Π left right
    first second combine : B →∙ A
    first = fst , refl
    second = snd , refl
    combine = (λ h → fst h ∙ snd h) , sym (rUnit refl)

    l : first ∘∙ total ≡ f
    l = ∙Π∘∙ m left right first
      ∙ cong₂ ∙Π (→∙Homogeneous≡ hom refl) (→∙Homogeneous≡ hom refl) ∙ ∙Π-rUnit f
    r : second ∘∙ total ≡ g
    r = ∙Π∘∙ m left right second
      ∙ cong₂ ∙Π (→∙Homogeneous≡ hom refl) (→∙Homogeneous≡ hom refl) ∙ ∙Π-lUnit g
    add : combine ∘∙ total ≡ ∙Π f g
    add = ∙Π∘∙ m left right combine
      ∙ cong₂ ∙Π (→∙Homogeneous≡ hom (funExt λ x → sym (rUnit (fst f x))))
        (→∙Homogeneous≡ hom (funExt λ x → sym (lUnit (fst g x))))

    abstract
      value : (x : typ X) → fst (∙Π f g) x ≡ fst f x ∙ fst g x
      value x = cong (λ h → fst h x) (sym add)
        ∙ cong₂ _∙_ (cong (λ h → fst h x) l) (cong (λ h → fst h x) r)

module Flip (m n : ℕ) where
  X = S₊∙ (suc m)
  Y = S₊∙ (suc n)
  Pair = X →∙ Maps (suc n)
  map : Pair → Y →∙ Maps (suc m)
  fst (map f) y = (λ x → fst (fst f x) y) , cong (λ h → fst h y) (snd f)
  snd (map f) = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → snd (fst f x))

  private
    at : {k : ℕ} → S₊ k → Maps k →∙ A
    at x = (λ h → fst h x) , refl
    coord : {k l : ℕ} (f g : S₊∙ (suc k) →∙ Maps l) (x : S₊ (suc k)) (y : S₊ l) →
      fst (fst (∙Π f g) x) y ≡ fst (fst f x) y ∙ fst (fst g x) y
    coord {k} f g x y = cong (λ h → fst h x) (∙Π∘∙ k f g (at y))
      ∙ Pointwise.value k (at y ∘∙ f) (at y ∘∙ g) x

    abstract
      add : (f g : Pair) → map (∙Π f g) ≡ ∙Π (map f) (map g)
      add f g = →∙Homogeneous≡ (homogeneous _) (funExt λ y →
        →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
          coord f g x y ∙ sym (coord (map f) (map g) y x)))

  hom : GroupHom (π'Gr m (Maps (suc n))) (π'Gr n (Maps (suc m)))
  hom = ST.map map , makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
    λ f g → cong ST.∣_∣₂ (add f g))

module On (a : S₊∙ 6 →∙ S₊∙ 3) (rep : ST.∣ a ∣₂ ≡ W.element) where
  p = π'∘∙Hom 4 (restrict a)
  private
    unit : S₊∙ 3 →∙ Maps 5
    unit = Ω→SphereMap∙ 5 {A = A} ∘∙ S.unit

    send = compGroupHom (π'∘∙Hom 5 unit) (Flip.hom 5 4)

  w : fst G
  w = ST.∣ Flip.map 2 4 unit ∣₂

  private
    agree : fst p w ≡ fst send W.element
    agree = cong ST.∣_∣₂ (→∙Homogeneous≡ (homogeneous 6)
      (funExt λ x → →∙Homogeneous≡ (isHomogeneousPath _ _) refl)) ∙ cong (fst send) rep

    abstract
      reflect : fst p w ≡ 1π' 5 → ST.∣ S.unit ∘∙ a ∣₂ ≡ 1π' 6
      reflect e = T.rec (ST.squash₂ _ _) (λ q → cong ST.∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → backward q x)))
        (Iso.fun (ST.PathIdTrunc₀Iso {a = restrict a ∘∙ Flip.map 2 4 unit}
          {b = const∙ _ _}) e)
        where
        backward : restrict a ∘∙ Flip.map 2 4 unit ≡ const∙ _ _ →
          (x : S₊ 6) → fst S.unit (fst a x) ≡ refl
        backward q x = let i = IsoΩSphereMap {A = A} 5 in
          sym (Iso.ret i (fst S.unit (fst a x))) ∙ cong (Iso.inv i)
            (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ y →
              cong (λ f → fst (fst f y) x) q) ∙ sym (Ω→SphereMapId2 5 {A = A})) ∙ Iso.ret i refl

  abstract
    period : pos 3 ℤ[ H ]· fst p w ≡ 1π' 5
    period = cong (pos 3 ℤ[ H ]·_) agree ∙ sym (homPresℤ· send W.element (pos 3))
      ∙ cong (fst send) W.period ∙ IsGroupHom.pres1 (snd send)

    nonzero : ¬ fst p w ≡ 1π' 5
    nonzero e = W.nonzero (S.survives a rep (reflect e))
