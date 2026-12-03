{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashZero where

-- Actual zero-smash nullhomotopies, obtained by factorization through
-- the contractible smash with Unit. The right nullhomotopy is explicitly
-- normalized at the both-zero corner to agree with the left one.
-- This gives a coherent overlap for any two supplied pointed nullhomotopies.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Unit.Base using (Unit*∙; tt*)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
import HopfInvariantOne.Geometry.SmashMapping as S

private variable ℓ : Level

unit-maps-contractible : (Y : Pointed ℓ) → isContr (Unit*∙ {ℓ} →∙ Y)
unit-maps-contractible Y .fst = const∙ Unit*∙ Y
unit-maps-contractible Y .snd = →∙J
  (λ y F → const∙ Unit*∙ (typ Y , y) ≡ F)
  (λ F → ΣPathP ((funExt λ { tt* → refl }) , refl))

contractible-target-maps : (X Y : Pointed ℓ) → isContr (typ Y) → isContr (X →∙ Y)
contractible-target-maps X Y contr = isContrΣ (isContrΠ (λ _ → contr))
  (λ F → isContr→isContrPath contr (F (pt X)) (pt Y))

unit-left-maps : (B Z : Pointed ℓ) → isContr ((Unit*∙ {ℓ} ⋀∙ B) →∙ Z)
unit-left-maps B Z = isOfHLevelRetractFromIso 0 (invIso (S.adjunctionIso Unit*∙ B Z))
  (unit-maps-contractible (B →∙ Z ∙))

unit-right-maps : (A Z : Pointed ℓ) → isContr ((A ⋀∙ Unit*∙ {ℓ}) →∙ Z)
unit-right-maps A Z = isOfHLevelRetractFromIso 0 (invIso (S.adjunctionIso A Unit*∙ Z))
  (contractible-target-maps A (Unit*∙ →∙ Z ∙) (unit-maps-contractible Z))

to-unit : (A : Pointed ℓ) → A →∙ Unit*∙ {ℓ}
to-unit A = (λ _ → tt*) , refl

from-unit : (A : Pointed ℓ) → Unit*∙ {ℓ} →∙ A
from-unit A = const∙ Unit*∙ A

constant-compose : {A B C : Pointed ℓ} (f : A →∙ B)
  → const∙ B C ∘∙ f ≡ const∙ A C
constant-compose f = ΣPathP (refl , sym (rUnit refl))

zero-left : (A A' : Pointed ℓ) {B B' : Pointed ℓ} (g : B →∙ B')
  → (const∙ A A' ⋀→∙ g) ≡ const∙ (A ⋀∙ B) (A' ⋀∙ B')
zero-left A A' {B = B} {B' = B'} g =
  cong₂ _⋀→∙_ (sym (constant-compose {C = A'} (to-unit A))) (sym (∘∙-idʳ g))
  ∙ ⋀→∙-comp (to-unit A) (from-unit A') g (idfun∙ B')
  ∙ cong (λ (k : (Unit*∙ ⋀∙ B') →∙ (A' ⋀∙ B')) → k ∘∙ inner)
      (isContr→isProp (unit-left-maps B' (A' ⋀∙ B')) outer
        (const∙ (Unit*∙ ⋀∙ B') (A' ⋀∙ B')))
  ∙ constant-compose inner
  where
  inner : (A ⋀∙ B) →∙ (Unit*∙ ⋀∙ B')
  inner = to-unit A ⋀→∙ g
  outer : (Unit*∙ ⋀∙ B') →∙ (A' ⋀∙ B')
  outer = from-unit A' ⋀→∙ idfun∙ B'

zero-right-raw : {A A' : Pointed ℓ} (B B' : Pointed ℓ) (f : A →∙ A')
  → (f ⋀→∙ const∙ B B') ≡ const∙ (A ⋀∙ B) (A' ⋀∙ B')
zero-right-raw {A = A} {A' = A'} B B' f =
  cong₂ _⋀→∙_ (sym (∘∙-idʳ f)) (sym (constant-compose {C = B'} (to-unit B)))
  ∙ ⋀→∙-comp f (idfun∙ A') (to-unit B) (from-unit B')
  ∙ cong (λ (k : (A' ⋀∙ Unit*∙) →∙ (A' ⋀∙ B')) → k ∘∙ inner)
      (isContr→isProp (unit-right-maps A' (A' ⋀∙ B')) outer
        (const∙ (A' ⋀∙ Unit*∙) (A' ⋀∙ B')))
  ∙ constant-compose inner
  where
  inner : (A ⋀∙ B) →∙ (A' ⋀∙ Unit*∙)
  inner = f ⋀→∙ to-unit B
  outer : (A' ⋀∙ Unit*∙) →∙ (A' ⋀∙ B')
  outer = idfun∙ A' ⋀→∙ from-unit B'

module Coherent (A A' B B' : Pointed ℓ) where
  zeroF = const∙ A A'
  zeroG = const∙ B B'
  zero = const∙ (A ⋀∙ B) (A' ⋀∙ B')

  corner-correction : zero ≡ zero
  corner-correction = sym (zero-right-raw B B' zeroF) ∙ zero-left A A' zeroG

  left : (g : B →∙ B') → zeroF ⋀→∙ g ≡ zero
  left = zero-left A A'

  right : (f : A →∙ A') → f ⋀→∙ zeroG ≡ zero
  right f = zero-right-raw B B' f ∙ corner-correction

  both-zero : right zeroF ≡ left zeroG
  both-zero = compPathl-cancel (zero-right-raw B B' zeroF) (zero-left A A' zeroG)

  left-natural : {g g' : B →∙ B'} (p : g ≡ g')
    → cong (zeroF ⋀→∙_) p ∙ left g' ≡ left g
  left-natural {g} = J (λ g' p → cong (zeroF ⋀→∙_) p ∙ left g' ≡ left g)
    (sym (lUnit (left g)))

  right-natural : {f f' : A →∙ A'} (p : f ≡ f')
    → cong (_⋀→∙ zeroG) p ∙ right f' ≡ right f
  right-natural {f} = J (λ f' p → cong (_⋀→∙ zeroG) p ∙ right f' ≡ right f)
    (sym (lUnit (right f)))

  left-null : {f : A →∙ A'} (g : B →∙ B') → f ≡ zeroF → f ⋀→∙ g ≡ zero
  left-null g p = cong (_⋀→∙ g) p ∙ left g

  right-null : (f : A →∙ A') {g : B →∙ B'} → g ≡ zeroG → f ⋀→∙ g ≡ zero
  right-null f q = cong (f ⋀→∙_) q ∙ right f

  -- Equality of the complete paths, hence the required square on the
  -- overlap when both factors have their specified nullhomotopies.
  overlap-coherence : {f : A →∙ A'} {g : B →∙ B'} (p : f ≡ zeroF) (q : g ≡ zeroG)
    → left-null g p ≡ right-null f q
  overlap-coherence {f} {g} p q =
    J (λ f p' → (g : B →∙ B') (q' : zeroG ≡ g)
        → left-null g (sym p') ≡ right-null f (sym q'))
      (λ g q' → J (λ g q' → left-null g refl ≡ right-null zeroF (sym q'))
        (sym (lUnit (left zeroG)) ∙ sym both-zero ∙ lUnit (right zeroF)) q')
      (sym p) g (sym q)
