{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SignedSingleLoopBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-compose-point)
import HopfInvariantOne.Geometry.SingleLoopSecondaryShift as Target
import HopfInvariantOne.Geometry.RelativeLoopShift as Fiber
import HopfInvariantOne.Geometry.IteratedLoopHomotopyShift as S
import HopfInvariantOne.Geometry.IteratedLoopShiftNaturality as Nat
import HopfInvariantOne.Geometry.FiberSquareNaturality as F
import HopfInvariantOne.Serre.LESBoundaryInterchange as Sign
import HopfInvariantOne.Serre.ShiftedBoundaryCompatibility as Inverse
import HopfInvariantOne.Serre.SecondInputPairingShift as Flat

one : (X : Pointed₀) (n : ℕ) (x : πAb n (Ω X) .fst) → S.iterated 1 n X .fst .fst x ≡ S.one n X .fst .fst x
one X n x = Flat.raise 0 n X x ∙ transportRefl (S.one n X .fst .fst x)

module At {X Y : Pointed₀} (f : X →∙ Y) (n : ℕ) (hom : isHomogeneous (fiber∙ f)) where
  private
    V = fiber∙ f
    k = F.boundary f
    j = F.boundary (Ω→ f)
    back = ≃∙map (Fiber.fiber-loop-equivalence 1 f)
    neg = Sign.inverse-loop (Ω Y)
    p : back ∘∙ j ≡ Ω→ k ∘∙ neg
    p = Sign.Iterated.step f hom 0 ∙ cong (λ u → Ω→ u ∘∙ neg) (∘∙-idʳ k)
    o = S.one n V
    y = S.one n (Ω Y)
    w = S.one (suc n) Y
    abs = πAbMap (suc n) k
    output : AbGroupHom (πAb n (Ω (Ω Y))) (πAb (suc n) V)
    output = compGroupHom (πAbMap n (Ω→ k)) (GroupEquiv→GroupHom o)
  abstract
    boundary : ((v : πAb (suc n) V .fst) → AbGroupStr.-_ (πAb (suc n) V .snd) v ≡ v) → Target.Row.Boundary f n
    boundary self x = one V n (πAbMap n back .fst (πAbMap n j .fst z))
      ∙ cong (o .fst .fst) (sym (πAbMap-compose-point n back j z)
        ∙ cong (λ h → πAbMap n h .fst z) p ∙ πAbMap-compose-point n (Ω→ k) neg z)
      ∙ cong (output .fst) (Inverse.inversion-on-homotopy n (Ω Y) z)
      ∙ IsGroupHom.presinv (output .snd) z ∙ self _
      ∙ sym (Nat.one-natural-point n k z) ∙ cong (abs .fst) (secEq (y .fst) x
        ∙ sym (retEq (w .fst) x) ∙ cong (invEq (w .fst)) (sym (one Y (suc n) x)))
      where
      z : πAb n (Ω (Ω Y)) .fst
      z = invEq (y .fst) x
