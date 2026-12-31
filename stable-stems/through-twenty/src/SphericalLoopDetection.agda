{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

-- A simultaneous detection theorem for iterated loop spaces.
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
import SphericalCartanDetection
import SphericalSquareCoefficients
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order using (_≤_)
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
import IntegralPairing
import ProjectiveAction
import SphericalProjectivePair

module SphericalLoopDetection (q a : ℕ) (bound : suc a ≤ suc q)
  (odd : choose₂ (2 + q) (suc a) ≡ true)
  (Y : Pointed₀) (j : Ω (S₊∙ (3 + q)) →∙ ProjectiveAction.Loops a Y)
  (add : (x y : typ (Ω (S₊∙ (3 + q)))) → fst j (x ∙ y) ≡ fst j x ∙ fst j y) where

open SphericalCartanDetection.Sphere q using (b)
open SphericalSquareCoefficients.At (suc q) using (n; m; degree)
open SphericalProjectivePair q a bound odd using (Family; start; cup; detects-pair)
module M = IntegralPairing.At (suc q)
module Product = ProjectiveAction.On a Y
X = ProjectiveAction.Loops a Y
private
  r = suc a
  d = m + r
bottom : S₊∙ n →∙ X
bottom = j ∘∙ toSuspPointed (S₊∙ n)
Witness = Σ[ u ∈ coHomRed m ℤ/2 X ] ¬ (SqRed⁺ m r u ≡ 0ₕ∙ d)

external : M.D → K m
external z = subst K degree (⌣ₖ₂ {n = n} {m = n} (b (fst z)) (b (snd z)))
Reads : (typ X → K m) → Type₀
Reads v = (z : M.D) → v (fst j (M.pair z)) ≡ external z

pull : Product.Product → (typ X → K m) → Family
pull μ v p g = v (fst μ p (λ i → fst bottom (g i)))

abstract
  on-product : (μ : Product.Product) (v : typ X → K m) → Reads v → pull μ v start ≡ cup
  on-product μ v h = funExt λ g →
    cong v (snd μ (λ i → fst bottom (g i)) ∙ sym (add (M.σ (g true)) (M.σ (g false))))
    ∙ h (g true , g false)

  nonzero : (v : typ X → K m) → Reads v →
    ((x : typ X) → Path (K d) (Sq⁺ m r (v x)) (o d)) → ⊥
  nonzero v h k = T.rec isProp⊥ (λ μ → detects-pair (pull μ v) T.∣ on-product μ v h ∣₁
    (λ p g → k (fst μ p (λ i → fst bottom (g i))))) Product.construct

  witness : (v : X →∙ EM∙ ℤ/2 m) → Reads (fst v) → Witness
  witness v h = ST.∣ v ∣₂ , λ e → T.rec isProp⊥ (λ p → nonzero (fst v) h (funExt⁻ (cong fst p)))
    (Iso.fun (ST.PathIdTrunc₀Iso {a = Sq⁺∙ m r ∘∙ v} {b = const∙ X (EM∙ ℤ/2 d)}) e)

  pointed : (v : typ X → K m) → Reads v → T.∥ Witness ∥₁
  pointed v h = T.map (λ p → witness (v , p) h) (inhabited
    (isConnectedPath 1 (isConnectedSubtr 2 (suc q + n)
      (subst (λ l → isConnected l (K m)) (+-comm 2 (suc q + n)) (isConnectedEM m))) (v (pt X)) (o m)))

Extension : Type₀
Extension = (u : typ M.Y → M.A) → T.∥ Σ[ v ∈ (typ X → K m) ] v ∘ fst j ≡ M.ρ ∘ u ∥₁

abstract
  detect : Extension → T.∥ Witness ∥₁
  detect extend = T.rec T.squash₁ (λ { (u , h) →
    T.rec T.squash₁ (λ { (v , p) → pointed v (λ z →
      funExt⁻ p (M.pair z) ∙ h z) }) (extend u) }) (M.realize external)
