{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; +-comm)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool using (true; false)
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
module SphericalProjectivePair (i a : ℕ) (bound : suc a ≤ suc i) (odd : choose₂ (2 + i) (suc a) ≡ true) where

-- A degree-2n family extending the ordinary product over RPʳ
-- detects Sqʳ. Only the relative path is extended to RP∞.
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Homotopy.Connected
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.SteenrodSource.SqExtended
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2 using (⌣ₖ₂)
open import SphericalPower using (K; o)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import ProjectiveSkeleton as P
open import Cubical.Tactics.NatSolver using (solveℕ!)
import SphericalCartanDetection
import SphericalSquareCoefficients
open SphericalCartanDetection.Sphere i using (module A; b; module At)
open SphericalSquareCoefficients.At (suc i) using (n; m; degree)
private
  r = suc a
  d = m + r
open At r odd using (detects)
open import RelativePair
open import PairNorm
open Labels n
open Operations n
private module N = Norm n A.I.fundamental

norm : (I : Two) → Relative I m
norm I = subst (Relative I) degree (N.norm I)

private
  abstract
    value : (I : Two) (g : Lab I) → fst (norm I) g ≡ subst K degree (fst (N.norm I) g)
    value I g = sym (fromPathP (λ j → fst (transport-filler (cong (Relative I) degree) (N.norm I) j) g))

Space = P.RP r
start = P.origin r
I₂ : Space → Two
I₂ p = U (fst p)

cup : Raw standard m
cup g = subst K degree (⌣ₖ₂ {n = n} {m = n} (b (g true)) (b (g false)))

Family : Type₀
Family = (p : Space) → Raw (I₂ p) m
Zero : Family → Type₀
Zero f = (p : Space) (g : Lab (I₂ p)) → Path (K d) (Sq⁺ m r (f p g)) (o d)

private
  width : suc (suc i + r) ≡ i + (2 + r)
  width = solveℕ!
  R : K 1 → Type₀
  R t = square (U t) m r (norm (U t)) ≡ zero-class (U t) d

abstract
  relative : ((p : Space) → R (fst p)) → ⊥
  relative h = detects λ s t → cong (Sq⁺ m r) (sym (value (U t) (λ _ → s) ∙ cong (subst K degree) (N.diagonal s t)))
    ∙ cong (λ z → fst z (λ _ → s)) (P.extend r R
        (λ t → isOfHLevelPath' (suc r) (level d (suc r) solveℕ! (U t)) _ _) h t)

  universal : Zero (λ p → fst (norm (I₂ p))) → ⊥
  universal h = T.rec isProp⊥ (λ k → relative (λ p → ΣPathP (funExt (h p) , k p)))
    (P.dimension r (λ p → PathP (λ i → Axes (I₂ p) d (funExt (h p) i))
      (snd (square (I₂ p) m r (norm (I₂ p)))) (snd (zero-class (I₂ p) d)))
      (λ p → isConnectedPathP (suc r) (isConnectedSubtr (2 + r) i
        (subst (λ j → isConnected j (Axes (I₂ p) d (λ _ → o d))) width
          (axes d (suc i + r) solveℕ! (suc i , solveℕ!) (I₂ p) (λ _ → o d)))) _ _))

  based-equality : (f g : Relative standard m) → fst f ≡ fst g → f ≡ g
  based-equality f g e = T.rec (level m 1 solveℕ! standard f g)
    (λ k → ΣPathP (e , k)) (Dim.inhabited (isConnectedPathP 1
      {A = λ i → Axes standard m (e i)}
      (isConnectedSubtr 2 i (subst (λ j → isConnected j (Axes standard m (fst g))) (+-comm 2 i)
        (axes m (suc i) solveℕ! (suc i , solveℕ!) standard (fst g)))) (snd f) (snd g)))

  unique : (f : Family) → f start ≡ cup →
    T.∥ (f ≡ (λ p → fst (norm (I₂ p)))) ∥₁
  unique f e = T.map (λ u → funExt λ p → cong fst (P.based a
    (λ q → (f q , u q) ≡ norm (I₂ q))
    (λ q → level m 1 solveℕ! (I₂ q) _ _)
    (based-equality (f start , u start) (norm standard) (e ∙ sym (funExt λ g → value standard g ∙ cong (subst K degree) (N.ordered g)))) p))
    (P.dimension r (λ p → Axes (I₂ p) m (f p))
      (λ p → isConnectedSubtr (suc r) (fst bound)
        (subst (λ j → isConnected j (Axes (I₂ p) m (f p)))
          (sym (+-suc (fst bound) r ∙ cong suc (snd bound)))
          (axes m (suc i) solveℕ! (suc i , solveℕ!) (I₂ p) (f p)))))

  detects-pair : (f : Family) → T.∥ f start ≡ cup ∥₁ → Zero f → ⊥
  detects-pair f e h = T.rec isProp⊥ (λ p → T.rec isProp⊥
    (λ q → universal (subst Zero q h)) (unique f p)) e
