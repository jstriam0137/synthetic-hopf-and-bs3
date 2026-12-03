{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.PointedCofiberArrowNaturality where

-- Precomposition of the full normalized pointed cone along an actual
-- pointed arrow square. Its extension agrees with the actual specified
-- cofiber map, retaining the supplied square in the nullhomotopy formula.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.HITs.Pushout.Base using (cofib∙)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCounitNaturality as Cone
import HopfInvariantOne.Geometry.CofiberQuotientNaturality as Quotient

module Construction {ℓ : Level} {A B A' B' : Pointed ℓ}
  (f : A →∙ B) (g : A' →∙ B') (a : A →∙ A') (b : B →∙ B')
  (square : b ∘∙ f ≡ g ∘∙ a) where

  private module Q = Quotient.Construction f g a b square
  open Q public using (map; quotient-square)

  square-at : (x : typ A) → b .fst (f .fst x) ≡ g .fst (a .fst x)
  square-at x i = square i .fst x

  raw-precompose : (Z : Pointed ℓ) → Cof.ConeData (g .fst) Z → Cof.ConeData (f .fst) Z
  raw-precompose Z (q , h) = (λ y → q (b .fst y))
    , λ x → h (a .fst x) ∙ cong q (sym (square-at x))

  precompose : (Z : Pointed ℓ) → Cone.PointedCone g Z → Cone.PointedCone f Z
  precompose Z c = Cone.lift-pointed-cone f Z
    (raw-precompose Z (Cone.forget-pointed-cone g Z c))

  extension-precompose : (Z : Pointed ℓ) (c : Cone.PointedCone g Z)
    → Iso.fun (Cone.pointedConeMappingIso g Z) c ∘∙ map
      ≡ Iso.fun (Cone.pointedConeMappingIso f Z) (precompose Z c)
  extension-precompose Z c = Cof.extension-after-cofiber-map∙
    (f .fst) (g .fst) (a .fst) (b .fst) square-at (pt Z) (c .fst .fst)
    (λ x i → c .snd (~ i) .fst x)

  extraction-precompose : (Z : Pointed ℓ) (u : cofib∙ (g .fst) →∙ Z)
    → Iso.inv (Cone.pointedConeMappingIso f Z) (u ∘∙ map)
      ≡ precompose Z (Iso.inv (Cone.pointedConeMappingIso g Z) u)
  extraction-precompose Z u =
    cong (Iso.inv (Cone.pointedConeMappingIso f Z))
      (cong (_∘∙ map) (sym (Iso.sec (Cone.pointedConeMappingIso g Z) u))
       ∙ extension-precompose Z (Iso.inv (Cone.pointedConeMappingIso g Z) u))
    ∙ Iso.ret (Cone.pointedConeMappingIso f Z)
        (precompose Z (Iso.inv (Cone.pointedConeMappingIso g Z) u))

  codomain : (Z : Pointed ℓ) (c : Cone.PointedCone g Z)
    → precompose Z c .fst ≡ c .fst ∘∙ b
  codomain Z c =
    sym (Cof.PointedArrow.specified-extension-codomain f (d .fst) (d .snd))
    ∙ cong (_∘∙ Cof.PointedArrow.quotient f) (sym (extension-precompose Z c))
    ∙ ∘∙-assoc extension map (Cof.PointedArrow.quotient f)
    ∙ cong (extension ∘∙_) quotient-square
    ∙ sym (∘∙-assoc extension (Cof.PointedArrow.quotient g) b)
    ∙ cong (_∘∙ b) (Cof.PointedArrow.specified-extension-codomain g (c .fst) (c .snd))
    where
    d = precompose Z c
    extension = Iso.fun (Cone.pointedConeMappingIso g Z) c

  codomain-at : (Z : Pointed ℓ) (c : Cone.PointedCone g Z) (y : typ B)
    → cong (λ q → q .fst y) (codomain Z c) ≡ refl
  codomain-at Z c y =
    cong-∙ ev p₁ (p₂ ∙ p₃ ∙ p₄ ∙ p₅ ∙ p₆)
    ∙ loops-zero refl
      (cong-∙ ev p₂ (p₃ ∙ p₄ ∙ p₅ ∙ p₆)
      ∙ loops-zero refl
        (cong-∙ ev p₃ (p₄ ∙ p₅ ∙ p₆)
        ∙ loops-zero refl
          (cong-∙ ev p₄ (p₅ ∙ p₆)
          ∙ loops-zero refl (cong-∙ ev p₅ p₆ ∙ loops-zero refl refl))))
    where
    d = precompose Z c
    extension = Iso.fun (Cone.pointedConeMappingIso g Z) c
    ev : (B →∙ Z) → typ Z
    ev q = q .fst y
    p₁ = sym (Cof.PointedArrow.specified-extension-codomain f (d .fst) (d .snd))
    p₂ = cong (_∘∙ Cof.PointedArrow.quotient f) (sym (extension-precompose Z c))
    p₃ = ∘∙-assoc extension map (Cof.PointedArrow.quotient f)
    p₄ = cong (extension ∘∙_) quotient-square
    p₅ = sym (∘∙-assoc extension (Cof.PointedArrow.quotient g) b)
    p₆ = cong (_∘∙ b) (Cof.PointedArrow.specified-extension-codomain g (c .fst) (c .snd))

    loops-zero : {z : typ Z} {p q : z ≡ z} → p ≡ refl → q ≡ refl → p ∙ q ≡ refl
    loops-zero p-zero q-zero = cong₂ _∙_ p-zero q-zero ∙ sym (rUnit refl)

  null-at : (Z : Pointed ℓ) (c : Cone.PointedCone g Z) (x : typ A)
    → cong (λ q → q .fst x) (precompose Z c .snd)
      ≡ cong (c .fst .fst) (square-at x)
        ∙ cong (λ q → q .fst (a .fst x)) (c .snd)
  null-at Z c x = symDistr (λ i → c .snd (~ i) .fst (a .fst x))
    (cong (c .fst .fst) (sym (square-at x)))
