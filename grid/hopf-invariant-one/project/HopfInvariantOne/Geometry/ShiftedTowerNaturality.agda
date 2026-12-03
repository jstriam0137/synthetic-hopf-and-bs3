{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.ShiftedTowerNaturality where

-- Naturality in the actual adjacent homotopy degrees of the canonical
-- relative d1 and its heterogeneous d2 window.  The generic result
-- records the precise homogeneity needed for the unlooped fiber square.
-- FiniteEMShiftedNaturality constructs it for the actual finite towers.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (homotopy-loop-shift-one)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
import HopfInvariantOne.Geometry.CanonicalLoopLES as Canonical
import HopfInvariantOne.Geometry.ShiftedCanonicalLES as Shifted
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.LayerEvaluationDuality as Duality
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Window
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.ExactCouple.FiniteWindowNaturality as WN

private
  variable
    ℓ : Level

module HomotopySquare {A B C D : Pointed ℓ}
  (f : A →∙ B) (g : C →∙ D) (a : A →∙ C) (b : B →∙ D)
  (square : b ∘∙ f ≡ g ∘∙ a) where

  module S = Fiber.Square f g a b square

  onFiber : (n : ℕ) → AbGroupHom (πAb n (fiber∙ f)) (πAb n (fiber∙ g))
  onFiber n = πAbMap n S.on-fiber

  projection-natural : (n : ℕ) (x : πAb n (fiber∙ f) .fst)
    → πAbMap n a .fst (πAbMap n (Fiber.projection f) .fst x)
      ≡ πAbMap n (Fiber.projection g) .fst (onFiber n .fst x)
  projection-natural n = Canonical.πAbMap-square n
    (Fiber.projection f) (Fiber.projection g) S.on-fiber a (sym S.projection-square)

  boundary-natural : isHomogeneous (fiber∙ g)
    → (n : ℕ) (x : πAb (suc n) B .fst)
    → onFiber n .fst (Shifted.Sequence.boundary f n .fst x)
      ≡ Shifted.Sequence.boundary g n .fst (πAbMap (suc n) b .fst x)
  boundary-natural homogeneous n x = Canonical.πAbMap-square n
      (Fiber.boundary f) (Fiber.boundary g) (Ω→ b) S.on-fiber
      (S.boundary-square homogeneous)
      (invEq (homotopy-loop-shift-one n B .fst) x)
    ∙ cong (πAbMap n (Fiber.boundary g) .fst)
      (sym (Shifted.inverse-loop-shift-natural n b x))

  forward-natural : (n : ℕ) (x : πAb n A .fst)
    → πAbMap n b .fst (πAbMap n f .fst x)
      ≡ πAbMap n g .fst (πAbMap n a .fst x)
  forward-natural n = Canonical.πAbMap-square n f g a b square

module RelativeSquare {A B C A' B' C' : Pointed₀}
  (f : A →∙ B) (g : B →∙ C) (f' : A' →∙ B') (g' : B' →∙ C')
  (a : A →∙ A') (b : B →∙ B') (c : C →∙ C')
  (first-square : b ∘∙ f ≡ f' ∘∙ a)
  (second-square : c ∘∙ g ≡ g' ∘∙ b) where

  module First = HomotopySquare f f' a b first-square
  module Second = HomotopySquare g g' b c second-square

  relative-first-natural : isHomogeneous (fiber∙ f')
    → (n : ℕ) (x : πAb (suc n) (fiber∙ g) .fst)
    → First.onFiber n .fst (Duality.Duality.relative-first-differential f g n .fst x)
      ≡ Duality.Duality.relative-first-differential f' g' n .fst (Second.onFiber (suc n) .fst x)
  relative-first-natural homogeneous n x =
    cong (First.onFiber n .fst) (Shifted.relative-first-as-boundary-projection f g n x)
    ∙ First.boundary-natural homogeneous n (πAbMap (suc n) (Fiber.projection g) .fst x)
    ∙ cong (Shifted.Sequence.boundary f' n .fst) (Second.projection-natural (suc n) x)
    ∙ sym (Shifted.relative-first-as-boundary-projection f' g' n (Second.onFiber (suc n) .fst x))

record HomogeneousLayers (tower : TowerSix ℓ-zero) : Type₁ where
  private module T = TowerSix tower
  field
    homogeneous₀ : isHomogeneous (fiber∙ T.i₀)
    homogeneous₁ : isHomogeneous (fiber∙ T.i₁)
    homogeneous₂ : isHomogeneous (fiber∙ T.i₂)
    homogeneous₃ : isHomogeneous (fiber∙ T.i₃)
    homogeneous₄ : isHomogeneous (fiber∙ T.i₄)

module Naturality {first second : TowerSix ℓ-zero}
  (morphism : TowerSixMap first second) (homogeneous : HomogeneousLayers second)
  (n : ℕ) where
  private
    module A = TowerSix first
    module B = TowerSix second
  open TowerSixMap morphism
  open HomogeneousLayers homogeneous
  module F = Window.Window first n
  module G = Window.Window second n

  module M₀ = HomotopySquare A.i₀ B.i₀ on₁ on₀ (sym square₀)
  module M₁ = HomotopySquare A.i₁ B.i₁ on₂ on₁ (sym square₁)
  module M₂ = HomotopySquare A.i₂ B.i₂ on₃ on₂ (sym square₂)
  module M₃ = HomotopySquare A.i₃ B.i₃ on₄ on₃ (sym square₃)
  module M₄ = HomotopySquare A.i₄ B.i₄ on₅ on₄ (sym square₄)

  module D₁ = RelativeSquare A.i₁ A.i₀ B.i₁ B.i₀ on₂ on₁ on₀ (sym square₁) (sym square₀)
  module D₂ = RelativeSquare A.i₂ A.i₁ B.i₂ B.i₁ on₃ on₂ on₁ (sym square₂) (sym square₁)
  module D₃ = RelativeSquare A.i₃ A.i₂ B.i₃ B.i₂ on₄ on₃ on₂ (sym square₃) (sym square₂)
  module D₄ = RelativeSquare A.i₄ A.i₃ B.i₄ B.i₃ on₅ on₄ on₃ (sym square₄) (sym square₃)

  source-map : H.ChainMap F.source G.source
  H.ChainMap.onIncoming source-map = M₀.onFiber (3 + n)
  H.ChainMap.onMiddle source-map = M₁.onFiber (2 + n)
  H.ChainMap.onOutgoing source-map = M₂.onFiber (suc n)
  H.ChainMap.incoming-square source-map = D₁.relative-first-natural homogeneous₁ (2 + n)
  H.ChainMap.outgoing-square source-map = D₂.relative-first-natural homogeneous₂ (suc n)

  target-map : H.ChainMap F.target G.target
  H.ChainMap.onIncoming target-map = M₂.onFiber (2 + n)
  H.ChainMap.onMiddle target-map = M₃.onFiber (suc n)
  H.ChainMap.onOutgoing target-map = M₄.onFiber n
  H.ChainMap.incoming-square target-map = D₃.relative-first-natural homogeneous₃ (suc n)
  H.ChainMap.outgoing-square target-map = D₄.relative-first-natural homogeneous₄ n

  window-map : WN.SecondaryWindowMap F.window G.window
  WN.SecondaryWindowMap.source-map window-map = source-map
  WN.SecondaryWindowMap.target-map window-map = target-map
  WN.SecondaryWindowMap.onB window-map = πAbMap (2 + n) on₂
  WN.SecondaryWindowMap.onC window-map = πAbMap (2 + n) on₃
  WN.SecondaryWindowMap.boundary-square window-map = M₁.projection-natural (2 + n)
  WN.SecondaryWindowMap.step-square window-map = M₂.forward-natural (2 + n)
  WN.SecondaryWindowMap.layer-square window-map = M₃.boundary-natural homogeneous₃ (suc n)
  WN.SecondaryWindowMap.priorBoundary-square window-map = M₂.projection-natural (2 + n)
  WN.SecondaryWindowMap.nextLayer-square window-map = M₂.boundary-natural homogeneous₂ (suc n)

  module Induced = WN.Induced window-map
  sourceHomologyMap = Induced.sourceHomologyMap
  targetHomologyMap = Induced.targetHomologyMap

  -- Equality of actual homomorphisms on the actual kernel/image quotients.
  -- Source relative degree is n+5; target relative degree is n+4 and
  -- its filtration position is two stages later.
  d₂-naturality-hom : compGroupHom F.geometric-d₂ targetHomologyMap
    ≡ compGroupHom sourceHomologyMap G.geometric-d₂
  d₂-naturality-hom = Induced.d2-naturality-hom
