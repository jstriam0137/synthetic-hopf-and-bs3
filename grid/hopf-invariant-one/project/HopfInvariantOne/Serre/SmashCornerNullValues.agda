{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.SmashCornerNullValues where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import Cubical.HITs.Pushout.Base as PO
import HopfInvariantOne.Serre.SmashCornerNulls as Nulls

private variable ℓ : Level

apply-three : {A B : Type ℓ} (f : A → B) {w x y z : A}
  (p : w ≡ x) (q : x ≡ y) (r : y ≡ z)
  → cong f (p ∙ q ∙ r) ≡ cong f p ∙ cong f q ∙ cong f r
apply-three f p q r = cong-∙ f p (q ∙ r) ∙ cong (cong f p ∙_) (cong-∙ f q r)

module Construction (X Y : Pointed ℓ) {A B : Type ℓ} (f : typ X → A) (g : typ Y → B) where
  module N = Nulls.Construction X Y f g
  module J = N.J

  module On (x : typ N.F) (y : typ N.G) where
    v : typ N.T
    v = PO.inr (x , y)

    left-arm-path : Path (typ (X ⋀∙ J.B∙)) (PO.inr (x .fst , g (y .fst))) (pt (X ⋀∙ J.B∙))
    left-arm-path = cong (λ b → PO.inr (x .fst , b)) (y .snd) ∙ sym (PO.push (PO.inl (x .fst)))

    right-arm-path : Path (typ (J.A∙ ⋀∙ Y)) (PO.inr (f (x .fst) , y .fst)) (pt (J.A∙ ⋀∙ Y))
    right-arm-path = cong (λ a → PO.inr (a , y .fst)) (x .snd) ∙ sym (PO.push (PO.inr (y .fst)))

    left-arm-computation : (λ i → N.left-arm i .fst v) ≡ left-arm-path
    left-arm-computation = apply-three (λ h → h .fst v) N.left-reduction
      (λ i → _⋀∙→refl_ {A = N.F} {B = N.G} fst (λ t → t .snd i)) N.LA.null
      ∙ sym (lUnit left-arm-path)
      where open import Cubical.HITs.SmashProduct.Base using (_⋀∙→refl_)

    right-arm-computation : (λ i → N.right-arm i .fst v) ≡ right-arm-path
    right-arm-computation = apply-three (λ h → h .fst v) N.right-reduction
      (λ i → _⋀∙→refl_ {A = N.F} {B = N.G} (λ t → t .snd i) fst) N.RA.null
      ∙ sym (lUnit right-arm-path)
      where open import Cubical.HITs.SmashProduct.Base using (_⋀∙→refl_)

    left-path : N.k .fst (N.u .fst v) ≡ pt N.P
    left-path = cong (J.U.left .fst) left-arm-path ∙ J.U.left .snd

    right-path : N.k .fst (N.u .fst v) ≡ pt N.P
    right-path = PO.push (PO.inr (x .fst , y .fst))
      ∙ cong (J.U.right .fst) right-arm-path ∙ J.U.right .snd

    left-computation : (λ i → N.left-null i .fst v) ≡ left-path
    left-computation = apply-three (λ h → h .fst v)
      (∘∙-assoc J.U.left J.S.vertical-before N.u)
      (cong (J.U.left ∘∙_) N.left-arm) (post∘∙ N.T J.U.left .snd)
      ∙ cong (λ p → refl ∙ cong (J.U.left .fst) p ∙ J.U.left .snd) left-arm-computation
      ∙ sym (lUnit left-path)

    right-computation : (λ i → N.right-null i .fst v) ≡ right-path
    right-computation = cong-∙ (λ h → h .fst v) (cong (_∘∙ N.u) J.U.glue)
      (∘∙-assoc J.U.right J.S.horizontal-before N.u
        ∙ cong (J.U.right ∘∙_) N.right-arm ∙ post∘∙ N.T J.U.right .snd)
      ∙ cong (PO.push (PO.inr (x .fst , y .fst)) ∙_)
        (apply-three (λ h → h .fst v) (∘∙-assoc J.U.right J.S.horizontal-before N.u)
          (cong (J.U.right ∘∙_) N.right-arm) (post∘∙ N.T J.U.right .snd)
        ∙ cong (λ p → refl ∙ cong (J.U.right .fst) p ∙ J.U.right .snd) right-arm-computation
        ∙ sym (lUnit (cong (J.U.right .fst) right-arm-path ∙ J.U.right .snd)))

    comparison-computation : N.comparison .fst v ≡ sym left-path ∙ right-path
    comparison-computation = cong-∙ (λ h → h .fst v) (sym N.left-null) N.right-null
      ∙ cong₂ _∙_ (cong sym left-computation) right-computation
