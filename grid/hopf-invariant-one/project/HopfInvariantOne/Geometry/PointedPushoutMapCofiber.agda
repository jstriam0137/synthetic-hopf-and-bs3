{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.PointedPushoutMapCofiber where

-- Apply cofiber/pushout interchange to the actual pointed pushout map.
-- The comparison with the raw span map checks its full glue expression.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib; cofib∙; inl; inr; push)
import HopfInvariantOne.Geometry.TransportConeFace as Face
import HopfInvariantOne.Geometry.PointedPushout as P
import HopfInvariantOne.Geometry.PointedPushoutMap as PM
import HopfInvariantOne.Geometry.CofiberPushoutMap as Raw
import HopfInvariantOne.Geometry.CofiberEquivalence as CE

private
  cong-seven : ∀ {ℓ ℓ'} {X : Type ℓ} {Y : Type ℓ'} (F : X → Y)
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : X}
    (p : x₀ ≡ x₁) (q : x₁ ≡ x₂) (r : x₂ ≡ x₃) (s : x₃ ≡ x₄)
    (t : x₄ ≡ x₅) (v : x₅ ≡ x₆) (w : x₆ ≡ x₇)
    → cong F (p ∙ q ∙ r ∙ s ∙ t ∙ v ∙ w)
      ≡ cong F p ∙ cong F q ∙ cong F r ∙ cong F s ∙ cong F t ∙ cong F v ∙ cong F w
  cong-seven F p q r s t v w =
    cong-∙ F p (q ∙ r ∙ s ∙ t ∙ v ∙ w)
    ∙ cong (cong F p ∙_)
      (cong-∙ F q (r ∙ s ∙ t ∙ v ∙ w)
      ∙ cong (cong F q ∙_)
        (cong-∙ F r (s ∙ t ∙ v ∙ w)
        ∙ cong (cong F r ∙_)
          (cong-∙ F s (t ∙ v ∙ w)
          ∙ cong (cong F s ∙_)
            (cong-∙ F t (v ∙ w)
            ∙ cong (cong F t ∙_) (cong-∙ F v w)))))

  erase-units : ∀ {ℓ} {X : Type ℓ} {x₀ x₁ x₂ x₃ : X}
    (p : x₀ ≡ x₁) (q : x₁ ≡ x₂) (r : x₂ ≡ x₃)
    → refl ∙ p ∙ refl ∙ q ∙ refl ∙ r ∙ refl ≡ p ∙∙ q ∙∙ r
  erase-units p q r =
    cong (λ t → refl ∙ p ∙ refl ∙ q ∙ refl ∙ t) (sym (rUnit r))
    ∙ cong (λ t → refl ∙ p ∙ refl ∙ q ∙ t) (sym (lUnit r))
    ∙ cong (λ t → refl ∙ p ∙ t) (sym (lUnit (q ∙ r)))
    ∙ sym (lUnit (p ∙ q ∙ r))
    ∙ sym (doubleCompPath≡compPath p q r)

module Construction {ℓ : Level} {A B C A' B' C' : Pointed ℓ}
  (f : A →∙ B) (g : A →∙ C) (f' : A' →∙ B') (g' : A' →∙ C')
  (a : A →∙ A') (b : B →∙ B') (c : C →∙ C')
  (left-square : b ∘∙ f ≡ f' ∘∙ a)
  (right-square : c ∘∙ g ≡ g' ∘∙ a) where

  module M = PM.Construction f g f' g' a b c left-square right-square
  module T = P.Universal f' g'
  module R = Raw.Construction (f .fst) (g .fst) (f' .fst) (g' .fst)
    (a .fst) (b .fst) (c .fst)
    (λ x i → left-square i .fst x) (λ x i → right-square i .fst x)

  glue-computation : (x : typ A)
    → (λ i → M.cocone .snd .snd i .fst x)
      ≡ (λ i → inl (left-square i .fst x))
          ∙∙ push (a .fst x) ∙∙ (λ i → inr (right-square (~ i) .fst x))
  glue-computation x =
    cong-seven (λ p → p .fst x)
      (∘∙-assoc T.left b f)
      (cong (T.left ∘∙_) left-square)
      (sym (∘∙-assoc T.left f' a))
      (cong (_∘∙ a) T.glue)
      (∘∙-assoc T.right g' a)
      (cong (T.right ∘∙_) (sym right-square))
      (sym (∘∙-assoc T.right c g))
    ∙ erase-units (λ i → inl (left-square i .fst x))
        (push (a .fst x)) (λ i → inr (right-square (~ i) .fst x))

  underlying-map : M.map .fst ≡ R.map
  underlying-map = funExt λ
    { (inl x) → refl
    ; (inr x) → refl
    ; (push x k) → λ j → glue-computation x j k
    }

  private
    module Change = CE.Construction (M.map .fst) R.map (idEquiv _) (idEquiv _)
      (λ x → funExt⁻ underlying-map x)

  equivalence : cofib∙ (M.map .fst) ≃∙ R.Target
  equivalence = compEquiv∙ Change.cofiberEquiv R.equivalence

  forward-ambient : (x : typ T.P)
    → equivalence .fst .fst (inr x) ≡ R.ambient x
  forward-ambient = R.forward-ambient



  module LeftFace (y : typ B) where
    module L = R.LeftCone y
    src : Path (cofib (M.map .fst)) (inl tt) (inr (inl (b .fst y)))
    src = push (inl y)
    raw : Path (cofib R.map) (inl tt) (inr (inl (b .fst y)))
    raw = push (inl y)

    change-face : cong (Change.cofiberEquiv .fst .fst) src ≡ raw
    change-face = sym (rUnit raw)
    face = Face.pull (Change.cofiberEquiv .fst .fst) (R.equivalence .fst .fst)
      src raw change-face R.forward-base (R.forward-left (b .fst y)) L.presented L.face
