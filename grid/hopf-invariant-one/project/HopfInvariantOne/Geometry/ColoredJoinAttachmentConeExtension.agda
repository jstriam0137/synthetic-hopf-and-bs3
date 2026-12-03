{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinAttachmentConeExtension where

-- With the previous skeleton map fixed, extension over the actual cone
-- pair is equivalent to giving radial paths and one specified side
-- square. Both end values and all radial faces are retained.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; idIso; invIso; compIso)
open import Cubical.Foundations.Equiv using (fiber; isEquiv)
open import Cubical.Foundations.HLevels using (isContrRetract; isContr→isProp)
open import Cubical.Data.Sigma using (Σ; Σ-syntax; Σ-cong-iso; Σ-contractFstIso)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import HopfInvariantOne.Geometry.ColoredJoinAttachmentFaces using (Cone; module Pair)

private
  variable ℓ ℓ' : Level

to-apex : {X : Type ℓ} (x : Cone X) → x ≡ inr tt
to-apex (inl x) = push x
to-apex (inr tt) = refl
to-apex (push x i) j = push x (i ∨ j)

constants : (X : Type ℓ) (Z : Type ℓ') → Iso Z (Cone X → Z)
Iso.fun (constants X Z) z _ = z
Iso.inv (constants X Z) f = f (inr tt)
Iso.sec (constants X Z) f i x = f (to-apex x (~ i))
Iso.ret (constants X Z) z = refl

module At {B D : Type ℓ} (bd : B → D) {Z : Type ℓ'} (u : Pair.Boundary bd → Z) where
  module F = Pair bd
  Actual = Σ[ h ∈ (Cone D → Z) ] ((x : F.Boundary) → u x ≡ h (F.enter x))
  Centered = Σ[ z ∈ Z ] ((x : F.Boundary) → u x ≡ z)

  center-disk : Iso Centered Actual
  center-disk = Σ-cong-iso (constants D Z) (λ _ → idIso)

  Arms = Σ[ z ∈ Z ] ((x : Cone B) → u (inr x) ≡ z)
  private
    tip : Arms
    tip .fst = u (inr (inr tt))
    tip .snd x = cong (λ y → u (inr y)) (to-apex x)
    bound : isContr Arms
    bound = isContrRetract pack unpack (λ _ → refl)
      (isoToEquiv (constants B Z) .snd .isEquiv.equiv-proof (λ x → u (inr x)))
      where
      Fibr = fiber (Iso.fun (constants B Z)) (λ x → u (inr x))
      pack : Arms → Fibr
      pack (z , h) = z , (λ i x → h x (~ i))
      unpack : Fibr → Arms
      unpack (z , p) = z , (λ x i → p (~ i) x)
    contract : isContr Arms
    contract = tip , isContr→isProp bound tip

  Sides : Arms → Type _
  Sides (z , side) = Σ[ base ∈ ((d : D) → u (inl d) ≡ z) ]
    ((b : B) → PathP (λ i → u (push b i) ≡ z) (base (bd b)) (side (inl b)))

  split : Iso Centered (Σ Arms Sides)
  Iso.fun split (z , h) = (z , (λ x → h (inr x))) , (λ d → h (inl d)) , (λ b i → h (push b i))
  Iso.inv split ((z , side) , base , join) = z , λ where
    (inl d) → base d
    (inr x) → side x
    (push b i) → join b i
  Iso.sec split w = refl
  Iso.ret split (z , h) i .fst = z
  Iso.ret split (z , h) i .snd (inl d) = h (inl d)
  Iso.ret split (z , h) i .snd (inr x) = h (inr x)
  Iso.ret split (z , h) i .snd (push b j) = h (push b j)

  Reduced = Sides tip
  reduce : Iso Actual Reduced
  reduce = compIso (invIso center-disk) (compIso split (Σ-contractFstIso contract))
