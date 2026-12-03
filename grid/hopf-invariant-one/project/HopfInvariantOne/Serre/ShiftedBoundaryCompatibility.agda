{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.ShiftedBoundaryCompatibility where

-- A delooping square containing the actual loop-coordinate interchange
-- gives a sign on homotopy groups. On an exponent-two output group
-- this yields the commuting adjacent-degree boundary formula.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Path using (sym≡flipSquare; flipSquare≡cong-sym)
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^_; Ω^→)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-compose; map-compose-path)
open import HopfInvariantOne.Geometry.IteratedLoopShiftNaturality using (one-natural-point)
import HopfInvariantOne.Geometry.IteratedLoopHomotopyShift as Shift
open import HopfInvariantOne.Serre.LESBoundaryInterchange using (inverse-loop)

private variable ℓ : Level

invert-looped : (X : Pointed ℓ) → Ω→ (inverse-loop X) ≡ inverse-loop (Ω X)
invert-looped X = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ p →
  sym (rUnit (cong sym p)) ∙ sym (flipSquare≡cong-sym p) ∙ sym (sym≡flipSquare p))

invert-iterated : (r : ℕ) (X : Pointed ℓ)
  → Ω^→ (suc r) (inverse-loop X) ≡ inverse-loop ((Ω^ r) (Ω X))
invert-iterated zero X = invert-looped X
invert-iterated (suc r) X = cong Ω→ (invert-iterated r X) ∙ invert-looped ((Ω^ r) (Ω X))

inversion-on-homotopy : (n : ℕ) (X : Pointed ℓ) (x : πAb n (Ω X) .fst)
  → πAbMap n (inverse-loop X) .fst x ≡ AbGroupStr.-_ (πAb n (Ω X) .snd) x
inversion-on-homotopy n X = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ p → cong ST.∣_∣₂ (cong (λ h → h .fst p) (invert-iterated (suc n) X)))

module Construction {A B E F : Pointed ℓ} (a : A →∙ Ω B) (e : E →∙ Ω F)
  (j : Ω A →∙ E) (k : Ω B →∙ F)
  (square : e ∘∙ j ≡ (Ω→ k ∘∙ inverse-loop (Ω B)) ∘∙ Ω→ a)
  (n : ℕ) (self : (z : πAb (suc n) F .fst) → AbGroupStr.-_ (πAb (suc n) F .snd) z ≡ z) where
  source = Shift.one n A
  intermediate = Shift.one n (Ω B)
  target = Shift.one n F
  module Tg = AbGroupStr (πAb (suc n) F .snd)
  module Lg = AbGroupStr (πAb n (Ω (Ω B)) .snd)

  private
    remove-sign : (z : πAb n (Ω (Ω B)) .fst)
      → target .fst .fst (πAbMap n (Ω→ k) .fst (πAbMap n (inverse-loop (Ω B)) .fst z))
        ≡ target .fst .fst (πAbMap n (Ω→ k) .fst z)
    remove-sign z = cong (λ w → target .fst .fst (πAbMap n (Ω→ k) .fst w)) (inversion-on-homotopy n (Ω B) z)
      ∙ cong (target .fst .fst) (IsGroupHom.presinv (πAbMap n (Ω→ k) .snd) z)
      ∙ IsGroupHom.presinv (target .snd) (πAbMap n (Ω→ k) .fst z)
      ∙ self _

  abstract
    compatibility : (y : πAb n (Ω A) .fst)
      → target .fst .fst (πAbMap n e .fst (πAbMap n j .fst y))
        ≡ πAbMap (suc n) k .fst (πAbMap (suc n) a .fst (source .fst .fst y))
    compatibility y =
      cong (target .fst .fst) (map-compose-path n e j _ square y
        ∙ map-compose n (Ω→ k ∘∙ inverse-loop (Ω B)) (Ω→ a) y
        ∙ map-compose n (Ω→ k) (inverse-loop (Ω B)) (πAbMap n (Ω→ a) .fst y))
      ∙ remove-sign (πAbMap n (Ω→ a) .fst y)
      ∙ sym (one-natural-point n k (πAbMap n (Ω→ a) .fst y))
      ∙ cong (πAbMap (suc n) k .fst) (sym (one-natural-point n a y))
