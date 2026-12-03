{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.LoopedSphereObservationSquare where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Data.Fin.Properties using (isPropFin1)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.Loopspace using (Ω→; Ω^_; Ω^→; Ω^≃∙; Ω^→∘∙)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMProduct)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.LoopedSphereFundamental as Unit
import HopfInvariantOne.Geometry.FiberSquareNaturality as Square
import HopfInvariantOne.Geometry.RelativeLoopShift as Fiber

private
  loop-map : {A B : Pointed₀} (r : ℕ) (e : A ≃∙ B) → ≃∙map (Ω^≃∙ r e) ≡ Ω^→ r (≃∙map e)
  loop-map zero e = refl
  loop-map (suc r) e = cong Ω→ (loop-map r e)

  module Single (d : ℕ) where
    module A = Sphere.Initial d using (coordinates; module S; coordinate; fundamental)
    K = EM∙ ℤ/2 (suc d)
    read : EMProduct A.coordinates ≃∙ K
    read = isoToEquiv (iso (A.coordinate .fst) (λ a _ → a) (λ _ → refl)
      (λ f → funExt (λ j → cong f (isPropFin1 fzero j)))) , refl
    repeat : K ≃∙ EMProduct A.coordinates
    repeat = isoToEquiv (iso (λ a _ → a) (A.coordinate .fst)
      (λ f → funExt (λ j → cong f (isPropFin1 fzero j))) (λ _ → refl)) , refl
    on-q : ≃∙map read ∘∙ A.S.q ≡ A.fundamental
    on-q = →∙Homogeneous≡ (isHomogeneousEM (suc d)) refl
    repeat-q : ≃∙map repeat ∘∙ A.fundamental ≡ A.S.q
    repeat-q = ΣPathP (refl , sym (rUnit _))

module At {r d m : ℕ} (oriented : Unit.Oriented r d m) where
  module A = Sphere.Initial d using (coordinates; module S; coordinate; fundamental)
  module B = Sphere.Initial m using (coordinates; module S; coordinate; fundamental)
  open Unit.Oriented oriented public using (sphere-map; coefficients; on-fundamental)
  private
    lower = ≃∙map (Single.read d)
    upper = ≃∙map (Single.repeat m)
    coeff = ≃∙map coefficients

  layer-equivalence : EMProduct A.coordinates ≃∙ (Ω^ r) (EMProduct B.coordinates)
  layer-equivalence = compEquiv∙ (Single.read d) (compEquiv∙ coefficients (Ω^≃∙ r (Single.repeat m)))

  -- The comparison is the explicit composite so reassociation of the
  -- pointed maps is recorded in the actual observation square.
  comparison = (Ω^→ r upper ∘∙ coeff) ∘∙ lower

  is-equivalence-map : ≃∙map layer-equivalence ≡ comparison
  is-equivalence-map = cong (λ g → (g ∘∙ coeff) ∘∙ lower) (loop-map r (Single.repeat m))

  square : comparison ∘∙ A.S.q ≡ Ω^→ r B.S.q ∘∙ sphere-map
  square = ∘∙-assoc (Ω^→ r upper ∘∙ coeff) lower A.S.q ∙ cong ((Ω^→ r upper ∘∙ coeff) ∘∙_) (Single.on-q d)
    ∙ ∘∙-assoc (Ω^→ r upper) coeff A.fundamental
    ∙ cong (Ω^→ r upper ∘∙_) (sym on-fundamental)
    ∙ sym (∘∙-assoc (Ω^→ r upper) (Ω^→ r B.fundamental) sphere-map)
    ∙ cong (_∘∙ sphere-map) (sym (Ω^→∘∙ r upper B.fundamental) ∙ cong (Ω^→ r) (Single.repeat-q m))

  private
    module F = Square.Square A.S.q (Ω^→ r B.S.q) sphere-map comparison square
    e = Fiber.loop-fiber-equivalence r B.S.q
    forward = ≃∙map e
    back = ≃∙map (invEquiv∙ e)
    orig = Ω^→ r B.S.projection
    mid = Fiber.fiber-inclusion (Ω^→ r B.S.q)
    over : orig ∘∙ back ≡ mid
    over = cong (_∘∙ back) (sym (Fiber.loop-fiber-projection r B.S.q))
      ∙ ∘∙-assoc mid forward back ∙ cong (mid ∘∙_) (≃∙→ret/sec∙ e .snd) ∙ ∘∙-idˡ mid

  first-map : A.S.next →∙ (Ω^ r) B.S.next
  first-map = back ∘∙ F.on-fiber
  first-square : Ω^→ r B.S.projection ∘∙ first-map ≡ sphere-map ∘∙ A.S.projection
  first-square = sym (∘∙-assoc orig back F.on-fiber) ∙ cong (_∘∙ F.on-fiber) over ∙ F.projection-square
