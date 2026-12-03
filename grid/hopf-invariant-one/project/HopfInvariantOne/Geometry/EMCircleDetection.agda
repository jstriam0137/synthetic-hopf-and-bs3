{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.EMCircleDetection where

-- Looping reflects equality for maps out of a suspension, and therefore
-- for endomaps of the actual truncated-suspension presentation of EM.
-- This does not claim that looping is faithful on arbitrary spaces.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat hiding (elim)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.HITs.S1 using (S¹; base; loop)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso; toSusp)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)

private
  variable
    ℓ ℓ' : Level

S¹∙ : Pointed₀
S¹∙ = S₊∙ 1

looping-detects-suspension-maps : {A : Pointed ℓ} {B : Pointed ℓ'}
  (f g : Susp∙ (typ A) →∙ B)
  → Ω→ f ≡ Ω→ g → f ≡ g
looping-detects-suspension-maps {A = A} f g p =
  sym (Iso.sec ΩSuspAdjointIso f)
  ∙ cong (Iso.fun ΩSuspAdjointIso)
      (→∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ a → cong (λ h → h .fst (toSusp A a)) p))
  ∙ Iso.sec ΩSuspAdjointIso g

loop-as-circle : {A : Pointed ℓ} → typ (Ω A) → S¹∙ →∙ A
loop-as-circle {A = A} α .fst base = pt A
loop-as-circle α .fst (loop i) = α i
loop-as-circle α .snd = refl

circle-loop : {A : Pointed ℓ} → (S¹∙ →∙ A) → typ (Ω A)
circle-loop h = sym (h .snd) ∙∙ cong (h .fst) loop ∙∙ h .snd

circle-loop-composite : {A : Pointed ℓ} {B : Pointed ℓ'}
  (f : A →∙ B) (α : typ (Ω A))
  → circle-loop (f ∘∙ loop-as-circle α) ≡ Ω→ f .fst α
circle-loop-composite f α =
  cong (λ p → sym p ∙∙ cong (f .fst) α ∙∙ p)
    (sym (lUnit (f .snd)))

circle-precomposition-detects-loops : {A : Pointed ℓ} {B : Pointed ℓ'}
  (f g : A →∙ B)
  → ((h : S¹∙ →∙ A) → f ∘∙ h ≡ g ∘∙ h)
  → Ω→ f ≡ Ω→ g
circle-precomposition-detects-loops f g p =
  →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ α →
    sym (circle-loop-composite f α)
    ∙ cong circle-loop (p (loop-as-circle α))
    ∙ circle-loop-composite g α)

-- The source truncation can be eliminated into this equality because
-- the target is of the same (or smaller) homotopy level.  No choice or
-- elimination of a propositional truncation into a non-proposition is
-- involved.
looping-detects-EM-maps : (G : AbGroup ℓ) (H : AbGroup ℓ') (n : ℕ)
  (f g : EM∙ G (2 + n) →∙ EM∙ H (2 + n))
  → Ω→ f ≡ Ω→ g → f ≡ g
looping-detects-EM-maps G H n f g p =
  →∙Homogeneous≡ (isHomogeneousEM (2 + n)) (funExt
    (elim (2 + n)
      (λ _ → isOfHLevelPath (4 + n) (hLevelEM H (2 + n)) _ _)
      (λ x → cong (λ h → h .fst x) on-raw)))
  where
  inclusion : Susp∙ (EM-raw G (suc n)) →∙ EM∙ G (2 + n)
  inclusion = EM-raw→EM G (2 + n) , refl

  on-raw : f ∘∙ inclusion ≡ g ∘∙ inclusion
  on-raw = looping-detects-suspension-maps
    {A = EM-raw∙ G (suc n)} (f ∘∙ inclusion) (g ∘∙ inclusion)
    (Ω→∘∙ f inclusion
      ∙ cong (_∘∙ Ω→ inclusion) p
      ∙ sym (Ω→∘∙ g inclusion))

circle-precomposition-detects-EM-maps :
  (G : AbGroup ℓ) (H : AbGroup ℓ') (n : ℕ)
  (f g : EM∙ G (2 + n) →∙ EM∙ H (2 + n))
  → ((h : S¹∙ →∙ EM∙ G (2 + n)) → f ∘∙ h ≡ g ∘∙ h)
  → f ≡ g
circle-precomposition-detects-EM-maps G H n f g p =
  looping-detects-EM-maps G H n f g
    (circle-precomposition-detects-loops f g p)
