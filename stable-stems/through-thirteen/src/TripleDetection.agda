{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TripleDetection where

-- The only integral input left to the calculation is extension
-- from ΩS¹¹. The statement below also works for a single chosen
-- extension. No homology operations are used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2 using (⌣ₖ₂)
open import SphericalPower using (K; o)
open import DiagonalSquare using (b)
open import PairSquare using (Family; start; cup; detects-pair)
open import TripleBottom using (bottom; j; add)
import IntegralPairing
import TripleAction

module M = IntegralPairing.At 9
module Product = TripleAction.On (S₊∙ 13)
X = TripleAction.Triple (S₊∙ 13)
Witness = Σ[ u ∈ coHomRed 20 ℤ/2 X ] ¬ (SqRed⁺ 20 2 u ≡ 0ₕ∙ 22)

external : M.D → K 20
external z = ⌣ₖ₂ {n = 10} {m = 10} (b (fst z)) (b (snd z))
Reads : (typ X → K 20) → Type₀
Reads v = (z : M.D) → v (fst j (M.pair z)) ≡ external z

pull : Product.Product → (typ X → K 20) → Family
pull μ v p g = v (fst μ p (λ i → fst bottom (g i)))

abstract
  on-product : (μ : Product.Product) (v : typ X → K 20) → Reads v → pull μ v start ≡ cup
  on-product μ v h = funExt λ g →
    cong v (snd μ (λ i → fst bottom (g i)) ∙ sym (add (M.σ (g true)) (M.σ (g false))))
    ∙ h (g true , g false)

  nonzero : (v : typ X → K 20) → Reads v →
    ((x : typ X) → Path (K 22) (Sq⁺ 20 2 (v x)) (o 22)) → ⊥
  nonzero v h k = T.rec isProp⊥ (λ μ → detects-pair (pull μ v) T.∣ on-product μ v h ∣₁
    (λ p g → k (fst μ p (λ i → fst bottom (g i))))) Product.construct

  witness : (v : X →∙ EM∙ ℤ/2 20) → Reads (fst v) → Witness
  witness v h = ST.∣ v ∣₂ , λ e → T.rec isProp⊥ (λ p → nonzero (fst v) h (funExt⁻ (cong fst p)))
    (Iso.fun (ST.PathIdTrunc₀Iso {a = Sq⁺∙ 20 2 ∘∙ v} {b = const∙ X (EM∙ ℤ/2 22)}) e)

  pointed : (v : typ X → K 20) → Reads v → T.∥ Witness ∥₁
  pointed v h = T.map (λ p → witness (v , p) h) (inhabited
    (isConnectedPath 1 (isConnectedSubtr 2 19 (isConnectedEM 20)) (v (pt X)) (o 20)))

Extension : Type₀
Extension = (u : typ M.Y → M.A) → T.∥ Σ[ v ∈ (typ X → M.A) ] v ∘ fst j ≡ u ∥₁

abstract
  detect : Extension → T.∥ Witness ∥₁
  detect extend = T.rec T.squash₁ (λ { (u , h) →
    T.rec T.squash₁ (λ { (v , p) → pointed (M.ρ ∘ v) (λ z →
      cong M.ρ (funExt⁻ p (M.pair z)) ∙ h z) }) (extend u) }) (M.realize external)
