{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RelativeLoopedProjectionSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compGroupEquiv; GroupHom≡; GroupEquiv→GroupHom)
open import Cubical.Homotopy.Group.Base using (πIso)
open import Cubical.Homotopy.Group.LES using (Ω^Fibre≃∙retr)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-compose-point)
import HopfInvariantOne.Geometry.IteratedLoopHomotopyShift as Shift
import HopfInvariantOne.Geometry.IteratedLoopShiftNaturality as Natural
import HopfInvariantOne.Geometry.RelativeLoopShift as Fiber

-- The relative-to-absolute projection in the genuinely looped LES is
-- conjugate to the higher-degree projection in the original LES.
module At {X Y : Pointed₀} (r n : ℕ) (f : X →∙ Y) where
  private
    e = Fiber.loop-fiber-equivalence r f
    b = Fiber.fiber-loop-equivalence r f
    back = ≃∙map b
    incl = Fiber.fiber-inclusion f
    j = Fiber.fiber-inclusion (Ω^→ r f)
    pointed : Ω^→ r incl ∘∙ back ≡ j
    pointed = cong (_∘∙ back) (sym (Fiber.loop-fiber-projection r f))
      ∙ ∘∙-assoc j (≃∙map e) back ∙ cong (j ∘∙_) (Ω^Fibre≃∙retr r f) ∙ ∘∙-idˡ j

  relative : AbGroupEquiv (πAb n (fiber∙ (Ω^→ r f))) (πAb (r + n) (fiber∙ f))
  relative = compGroupEquiv (πIso b (suc n)) (Shift.iterated r n (fiber∙ f))
  absolute = Shift.iterated r n X
  point : (x : πAb n (fiber∙ (Ω^→ r f)) .fst) →
    πAbMap (r + n) incl .fst (relative .fst .fst x) ≡ absolute .fst .fst (πAbMap n j .fst x)
  point x = Natural.iterated-natural-point r n incl (πAbMap n back .fst x)
    ∙ cong (absolute .fst .fst)
      (sym (πAbMap-compose-point n (Ω^→ r incl) back x) ∙ cong (λ h → πAbMap n h .fst x) pointed)

  square : compGroupHom (GroupEquiv→GroupHom relative) (πAbMap (r + n) incl)
    ≡ compGroupHom (πAbMap n j) (GroupEquiv→GroupHom absolute)
  square = GroupHom≡ (funExt point)
