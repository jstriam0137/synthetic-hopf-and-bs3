{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.CartesianLeftConeLoop where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; symDistr; symInvo)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (inl; inr; push; cofib∙)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Continuation.CartesianCofiberFields as Box

private
  corner-at-refl : ∀ {ℓ} {X : Type ℓ} {x : X} → Box.corner refl (refl {x = x}) ≡ idIso
  corner-at-refl {x = x} = cong (λ m → m refl) (JRefl
    (λ y l → (r : x ≡ y) → Iso (l ≡ r) (PathP (λ i → x ≡ l i) refl r)) (λ _ → idIso))

  left-rotate : ∀ {ℓ} {X : Type ℓ} {x : X} {l : x ≡ x} (v : refl ≡ l) →
    Iso.fun (Box.corner l refl) (sym v) ≡ (λ i j → v j i)
  left-rotate {x = x} = J (λ l v → Iso.fun (Box.corner l refl) (sym v) ≡ (λ i j → v j i))
    (cong (λ e → Iso.fun e refl) (corner-at-refl {x = x}))

normal-rotation : ∀ {ℓ} {X : Type ℓ} {x : X} {v u : x ≡ x} (e : v ≡ refl) (s : v ≡ u) →
  Iso.fun (Box.corner u refl) (sym s ∙ e) ≡ (λ i j → (sym e ∙ s) j i)
normal-rotation e s = cong (Iso.fun (Box.corner _ refl))
  (cong (sym s ∙_) (sym (symInvo e)) ∙ sym (symDistr (sym e) s)) ∙ left-rotate (sym e ∙ s)

module At {ℓ : Level} {Z W : Pointed ℓ} (E : typ Z → pt W ≡ pt W) (zero : E (pt Z) ≡ refl)
  {C D : Type ℓ} (g : C → D) where
  private
    Const = const∙ (cofib∙ g) W
    P : Cof.ConeData g W
    P = (λ _ → pt W) , λ _ → refl
    c₀ = Cof.cone-to-map g W P

  axis : c₀ ≡ Const
  axis = ΣPathP ((funExt λ { (inl tt) → refl ; (inr _) → refl ; (push _ _) → refl }) , refl)

  module On (m : Cof.ConeData g Z) where
    r : P ≡ P
    r i = (λ d → E (m .fst d) i) , (λ c j → (sym zero ∙ cong E (m .snd c)) j i)
    curve : Const ≡ Const
    curve i .fst y = E (Cof.cone-to-map g Z m .fst y) i
    curve i .snd j = zero j i

    -- The uncollapsed cone has its own pointed apex. Normalize that apex
    -- while keeping both endpoints of the loop at the canonical constant.
    moves : PathP (λ j → cong (Cof.cone-to-map g W) r j ≡ curve j) axis axis
    moves j s .fst (inl tt) = zero (~ s) j
    moves j s .fst (inr d) = E (m .fst d) j
    moves j s .fst (push c k) = compPath-filler' (sym zero) (cong E (m .snd c)) (~ s) k j
    moves j s .snd k = zero (~ s ∨ k) j
