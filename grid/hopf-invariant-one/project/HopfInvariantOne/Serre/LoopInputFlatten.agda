{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.LoopInputFlatten where

-- Reassociation of a single input loop with all the actual loop shifts
-- used in the homotopy product. This is the pinned flipΩPath (a type
-- reassociation), not an interchange of two cubical coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^_; flipΩPath; flipΩIso)
open import HopfInvariantOne.Geometry.RawArrowSquareNaturality using (pointed-transport; pointed-transport-refl)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-identity-point)
open import HopfInvariantOne.Geometry.IteratedLoopShiftNaturality using (one-natural-point)
import HopfInvariantOne.Geometry.IteratedLoopHomotopyShift as Shift

private variable ℓ : Level

transport-value : {X Y : Pointed ℓ} (p : X ≡ Y) (x : typ X)
  → pointed-transport p .fst x ≡ transport (cong fst p) x
transport-value {X = X} p x = J (λ Y p → pointed-transport p .fst x ≡ transport (cong fst p) x)
  (cong (λ h → h .fst x) (pointed-transport-refl X) ∙ sym (transportRefl x)) p

loop-id : (X : Pointed ℓ) → Ω→ (idfun∙ X) ≡ idfun∙ (Ω X)
loop-id X = →∙Homogeneous≡ (isHomogeneousPath (typ X) refl) (funExt λ x → sym (rUnit x))

transport-loop : {X Y : Pointed ℓ} (p : X ≡ Y)
  → pointed-transport (cong Ω p) ≡ Ω→ (pointed-transport p)
transport-loop {X = X} p = J (λ Y p → pointed-transport (cong Ω p) ≡ Ω→ (pointed-transport p))
  (pointed-transport-refl (Ω X) ∙ sym (loop-id X) ∙ cong Ω→ (sym (pointed-transport-refl X))) p

flat : (m : ℕ) (D : Pointed ℓ) → (Ω^ m) (Ω D) →∙ (Ω^ (suc m)) D
flat m D = pointed-transport (sym (flipΩPath {A = D} m))
flat-value : (m : ℕ) (D : Pointed ℓ) (x : typ ((Ω^ m) (Ω D)))
  → flat m D .fst x ≡ Iso.inv (flipΩIso {A = D} m) x
flat-value m D = transport-value (sym (flipΩPath {A = D} m))
flat-suc : (m : ℕ) (D : Pointed ℓ) → flat (suc m) D ≡ Ω→ (flat m D)
flat-suc m D = transport-loop (sym (flipΩPath {A = D} m))

flatten : (m n : ℕ) (D : Pointed ℓ) (x : πAb n ((Ω^ m) (Ω D)) .fst)
  → Shift.one (m + n) D .fst .fst (Shift.iterated m n (Ω D) .fst .fst x)
    ≡ Shift.iterated (suc m) n D .fst .fst (πAbMap n (flat m D) .fst x)
flatten zero n D x = cong (Shift.one n D .fst .fst)
    (sym (cong (λ h → πAbMap n h .fst x) (pointed-transport-refl (Ω D)) ∙ map-identity-point n (Ω D) x))
  ∙ cong (λ e → e .fst .fst (πAbMap n (flat 0 D) .fst x))
      (sym (transportRefl (compGroupEquiv (Shift.one n D) (Shift.iterated 0 (suc n) D))))
flatten (suc m) n D x = transport (λ i → Shift.one (index i) D .fst .fst (left-fill i .fst .fst x)
      ≡ right-fill i .fst .fst (πAbMap n (flat (suc m) D) .fst x))
  (flatten m (suc n) D (Shift.one n ((Ω^ m) (Ω D)) .fst .fst x)
    ∙ cong (Shift.iterated (suc m) (suc n) D .fst .fst)
      (one-natural-point n (flat m D) x
      ∙ cong (λ h → Shift.one n ((Ω^ (suc m)) D) .fst .fst (πAbMap n h .fst x)) (sym (flat-suc m D))))
  where
  index = +-suc m n
  left-family = λ k → AbGroupEquiv (πAb n ((Ω^ (suc m)) (Ω D))) (πAb k (Ω D))
  right-family = λ k → AbGroupEquiv (πAb n ((Ω^ (suc (suc m))) D)) (πAb k D)
  left-fill = transport-filler (cong left-family index)
    (compGroupEquiv (Shift.one n ((Ω^ m) (Ω D))) (Shift.iterated m (suc n) (Ω D)))
  right-fill = transport-filler (cong right-family (+-suc (suc m) n))
    (compGroupEquiv (Shift.one n ((Ω^ (suc m)) D)) (Shift.iterated (suc m) (suc n) D))
