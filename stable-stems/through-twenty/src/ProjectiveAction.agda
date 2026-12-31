{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
open import Cubical.Data.Nat.Base using (ℕ; suc)
module ProjectiveAction (a : ℕ) where

-- Unordered multiplication of a pair of (r+1)-fold loops over
-- RPʳ for every r ≥ 1. Its value at the origin is concatenation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω^→; Ω^→pres∙; Ω^→∘∙)
open import Cubical.Homotopy.Connected
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import Cubical.Homotopy.Group.Base
import ProjectiveSkeleton as P
open import RelativePair using (Two; standard)
open import PairNorm using (U)
import ProjectivePinch
open import TripleBottom using (module Universal)
open import Cubical.Homotopy.Loopspace using (Ω^_)
r = suc a
d = suc r
open ProjectivePinch r using (W; incl; module At)
g = Universal.generator r

Loops : Pointed₀ → Pointed₀
Loops X = (Ω^ d) X
module M = At g

module On (Y : Pointed₀) where
  A = S₊∙ d
  maps : typ (Loops Y) → A →∙ Y
  maps = Cubical.Homotopy.Group.Base.Ω→SphereMap d {A = Y}
  fold : {I : Two} → (fst I → typ (Loops Y)) → W I →∙ Y
  fst (fold v) (inl tt) = pt Y
  fst (fold v) (inr (i , x)) = fst (maps (v i)) x
  fst (fold v) (push i t) = snd (maps (v i)) (~ t)
  snd (fold v) = refl

  product : (I : Two) → M.Pinch I → (fst I → typ (Loops Y)) → typ (Loops Y)
  product I z v = fst (Ω^→ d (fold {I} v)) (M.read {I} z)

  opaque
    axis : (I : Two) (v : fst I → typ (Loops Y)) (i : fst I) →
      fst (Ω^→ d (fold {I} v)) (fst (Ω^→ d (incl {I} i)) g) ≡ v i
    axis I v i = cong (λ h → fst h g)
      (sym (Ω^→∘∙ d (fold {I} v) (incl {I} i))
      ∙ cong (Ω^→ d) (ΣPathP (refl , sym (rUnit (snd (maps (v i)))))))
      ∙ Universal.evaluate r (v i)

    ordered : (v : fst standard → typ (Loops Y)) →
      product standard M.ordered v ≡ v true ∙ v false
    ordered v = Ω^→pres∙ (fold {standard} v) r _ _
      ∙ cong₂ _∙_ (axis standard v true) (axis standard v false)

  Family = (p : P.RP r) → (fst (U (fst p)) → typ (Loops Y)) → typ (Loops Y)
  Product = Σ[ μ ∈ Family ] ((v : fst standard → typ (Loops Y)) →
    μ (P.origin r) v ≡ v true ∙ v false)

  abstract
    construct : T.∥ Product ∥₁
    construct = T.rec T.squash₁ (λ s → T.map
      (λ h → (λ p → product (U (fst p)) (s p)) ,
        λ v → cong (λ z → product standard z v) h ∙ ordered v)
      (Dim.inhabited (isConnectedPath 1 (isConnectedSubtr' a 2 (M.connected standard))
        (s (P.origin r)) M.ordered)))
      (P.dimension r (λ p → M.Pinch (U (fst p))) (λ p → M.connected (U (fst p))))
