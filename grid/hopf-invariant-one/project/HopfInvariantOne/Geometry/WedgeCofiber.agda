{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.WedgeCofiber where

-- The actual pushout obtained by collapsing the first factor of a wedge
-- along f is the wedge of cofib(f) with the unchanged second factor.
-- The 3x3 construction keeps the original pushout paths.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Pushout.Base using (Pushout; cofib; cofib∙; inl; inr; push)
open import Cubical.HITs.Pushout.Properties using
  (3x3-span; pushoutIso; PushoutAlongEquiv; pushoutIdfunEquiv)
open import Cubical.HITs.Wedge.Base using (_⋁_; _⋁∙ₗ_; proj⋁ᵣ)

module Construction {ℓ : Level} (A B : Pointed ℓ) {T : Type ℓ} (f : typ A → T) where

  Target : Pointed ℓ
  Target = T , f (pt A)

  map : A ⋁ B → Target ⋁ B
  map (inl a) = inl (f a)
  map (inr b) = inr b
  map (push tt i) = push tt i

  Source : Pointed ℓ
  Source = Pushout (proj⋁ᵣ {A = A} {B = B}) map , inl (pt B)

  private
    open 3x3-span

    diagram : 3x3-span
    diagram .A00 = Unit
    diagram .A02 = Unit
    diagram .A04 = typ B
    diagram .A20 = typ A
    diagram .A22 = Unit
    diagram .A24 = typ B
    diagram .A40 = T
    diagram .A42 = Unit
    diagram .A44 = typ B
    diagram .f10 _ = tt
    diagram .f12 = idfun Unit
    diagram .f14 = idfun (typ B)
    diagram .f30 = f
    diagram .f32 = idfun Unit
    diagram .f34 = idfun (typ B)
    diagram .f01 = idfun Unit
    diagram .f21 _ = pt A
    diagram .f41 _ = f (pt A)
    diagram .f03 _ = pt B
    diagram .f23 _ = pt B
    diagram .f43 _ = pt B
    diagram .H11 _ = refl
    diagram .H13 _ = refl
    diagram .H31 _ = refl
    diagram .H33 _ = refl

    topIso : Iso (A0□ diagram) (typ B)
    topIso = PushoutAlongEquiv (idEquiv Unit) (λ _ → pt B)

    row-left : Iso.fun topIso ∘ f1□ diagram ≡ proj⋁ᵣ {A = A} {B = B}
    row-left = funExt λ
      { (inl a) → refl
      ; (inr b) → refl
      ; (push tt i) → λ j →
          (cong-∙∙ (Iso.fun topIso) refl (push tt) refl ∙ sym (rUnit refl)) j i
      }

    row-right : f3□ diagram ≡ map
    row-right = funExt λ
      { (inl a) → refl
      ; (inr b) → refl
      ; (push tt i) → λ j → rUnit (push tt) (~ j) i
      }

    rowsIso : Iso (A○□ diagram) (typ Source)
    rowsIso = pushoutIso (f1□ diagram) (f3□ diagram) proj⋁ᵣ map
      (idEquiv _) (isoToEquiv topIso) (idEquiv _) row-left row-right

    middleEquiv : A□2 diagram ≃ Unit
    middleEquiv = invEquiv (pushoutIdfunEquiv (idfun Unit))

    rightEquiv : A□4 diagram ≃ typ B
    rightEquiv = invEquiv (pushoutIdfunEquiv (idfun (typ B)))

    wedgeToColumns : Iso (cofib∙ f ⋁ B) (A□○ diagram)
    wedgeToColumns = pushoutIso (λ (_ : Unit) → inl tt) (λ (_ : Unit) → pt B)
      (f□1 diagram) (f□3 diagram)
      (invEquiv middleEquiv) (idEquiv _) (invEquiv rightEquiv) refl refl

  wedgeCofiberIso : Iso (typ Source) (cofib∙ f ⋁ B)
  wedgeCofiberIso = compIso (invIso rowsIso)
    (compIso (invIso (3x3-Iso diagram)) (invIso wedgeToColumns))

  backward : cofib∙ f ⋁ B → typ Source
  backward (inl (inl tt)) = inl (pt B)
  backward (inl (inr a)) = inr (inl a)
  backward (inl (push a i)) = push (inl a) i
  backward (inr b) = inl b
  backward (push tt i) = inl (pt B)

  backward-agrees : Iso.inv wedgeCofiberIso ≡ backward
  backward-agrees = funExt λ
    { (inl (inl tt)) → refl
    ; (inl (inr a)) → refl
    ; (inl (push a i)) → λ j → rUnit (push (inl a)) (~ j) i
    ; (inr b) → refl
    ; (push tt i) → λ j →
        (cong-∙∙ (Iso.fun rowsIso ∘ Iso.fun (3x3-Iso diagram))
          refl (push (inl tt)) refl ∙ sym (rUnit refl)) j i
    }

  -- The normalized inverse has literal constructor computations. Its
  -- two inverse laws come from the proved 3x3 isomorphism and the full
  -- path above, including the wedge glue and cofiber push paths.
  normalizedIso : Iso (typ Source) (cofib∙ f ⋁ B)
  normalizedIso .Iso.fun = Iso.fun wedgeCofiberIso
  normalizedIso .Iso.inv = backward
  normalizedIso .Iso.sec x = cong (Iso.fun wedgeCofiberIso)
    (sym (funExt⁻ backward-agrees x)) ∙ Iso.sec wedgeCofiberIso x
  normalizedIso .Iso.ret x = sym (funExt⁻ backward-agrees (Iso.fun wedgeCofiberIso x))
    ∙ Iso.ret wedgeCofiberIso x

  forward-first : (a : T)
    → Iso.fun wedgeCofiberIso (inr (inl a)) ≡ inl (inr a)
  forward-first a =
    cong (Iso.inv wedgeToColumns ∘ Iso.inv (3x3-Iso diagram))
      (Iso.ret rowsIso (inr (inl a)))
    ∙ Iso.ret wedgeToColumns (inl (inr a))

  forward-second : (b : typ B)
    → Iso.fun wedgeCofiberIso (inl b) ≡ inr b
  forward-second b =
    cong (Iso.inv wedgeToColumns ∘ Iso.inv (3x3-Iso diagram))
      (Iso.ret rowsIso (inl (inr b)))
    ∙ Iso.ret wedgeToColumns (inr b)

  wedgeCofiberEquiv : Source ≃∙ (cofib∙ f ⋁∙ₗ B)
  wedgeCofiberEquiv = isoToEquiv wedgeCofiberIso ,
    forward-second (pt B) ∙ sym (push tt)
