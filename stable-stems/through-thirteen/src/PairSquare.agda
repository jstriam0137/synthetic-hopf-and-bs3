{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PairSquare where

-- A degree-20 family over RP² with ordinary cup product at the
-- origin necessarily has nonzero Sq². We first impose relative
-- boundary conditions over RP². Only the relative path is then
-- extended to RP∞, where the diagonal calculation applies.
open import Cubical.Foundations.Prelude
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
open import DiagonalSquare using (module A; b; detects)
open import RelativePair
open import PairNorm
open Labels 10
open Operations 10
module N = Norm 10 A.I.fundamental

Space = P.RP 2
start = P.origin 2
I₂ : Space → Two
I₂ p = U (fst p)

cup : Raw standard 20
cup g = ⌣ₖ₂ {n = 10} {m = 10} (b (g true)) (b (g false))

Family : Type₀
Family = (p : Space) → Raw (I₂ p) 20
Zero : Family → Type₀
Zero f = (p : Space) (g : Lab (I₂ p)) → Path (K 22) (Sq⁺ 20 2 (f p g)) (o 22)

private
  R : K 1 → Type₀
  R t = square (U t) 20 2 (N.norm (U t)) ≡ zero-class (U t) 22

abstract
  relative : ((p : Space) → R (fst p)) → ⊥
  relative h = detects λ s t → cong (Sq⁺ 20 2) (sym (N.diagonal s t))
    ∙ cong (λ z → fst z (λ _ → s)) (P.extend 2 R
        (λ t → isOfHLevelPath' 3 (level 22 3 refl (U t)) _ _) h t)

  universal : Zero (λ p → fst (N.norm (I₂ p))) → ⊥
  universal h = T.rec isProp⊥ (λ k → relative (λ p → ΣPathP (funExt (h p) , k p)))
    (P.dimension 2 (λ p → PathP (λ i → Axes (I₂ p) 22 (funExt (h p) i))
      (snd (square (I₂ p) 20 2 (N.norm (I₂ p)))) (snd (zero-class (I₂ p) 22)))
      (λ p → isConnectedPathP 3 (isConnectedSubtr 4 8
        (axes 22 11 refl (9 , refl) (I₂ p) (λ _ → o 22))) _ _))

  based-equality : (f g : Relative standard 20) → fst f ≡ fst g → f ≡ g
  based-equality f g e = T.rec (level 20 1 refl standard f g)
    (λ k → ΣPathP (e , k)) (Dim.inhabited (isConnectedPathP 1
      {A = λ i → Axes standard 20 (e i)}
      (isConnectedSubtr 2 8 (axes 20 9 refl (9 , refl) standard (fst g))) (snd f) (snd g)))

  unique : (f : Family) → f start ≡ cup →
    T.∥ (f ≡ (λ p → fst (N.norm (I₂ p)))) ∥₁
  unique f e = T.map (λ a → funExt λ p → cong fst (P.based 1
    (λ q → (f q , a q) ≡ N.norm (I₂ q))
    (λ q → level 20 1 refl (I₂ q) _ _)
    (based-equality (f start , a start) (N.norm standard) (e ∙ sym (funExt N.ordered))) p))
    (P.dimension 2 (λ p → Axes (I₂ p) 20 (f p))
      (λ p → isConnectedSubtr 3 7 (axes 20 9 refl (9 , refl) (I₂ p) (f p))))

  detects-pair : (f : Family) → T.∥ f start ≡ cup ∥₁ → Zero f → ⊥
  detects-pair f e h = T.rec isProp⊥ (λ p → T.rec isProp⊥
    (λ q → universal (subst Zero q h)) (unique f p)) e
