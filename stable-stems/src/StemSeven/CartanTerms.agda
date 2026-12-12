{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CartanTerms where

-- Integral terms, permutation signs and the spherical restrictions.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; isSetℕ; module PlusBis)
open import Cubical.Data.Sum.Base using (inl)
open import Cubical.Data.Unit using (tt)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
open PlusBis

open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Properties using (isConnectedKn)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import StemSeven.EvenProjective using (X)
open import StemSeven.CartanKernel using (s)
open import StemSeven.CupBinomial using (cube)
open import StemSeven.LineCartan using (twocube)

terms : X → X → coHomK 8
terms x y = (x ⌣ₖ twocube y) +ₖ (y ⌣ₖ twocube x)

abstract
  commute22 : (x : coHomK 2) (y : coHomK 2) → x ⌣ₖ y ≡ y ⌣ₖ x
  commute22 x y = gradedComm'-⌣ₖ 2 2 x y ∙ -ₖ'-gen-inl-left 2 2 tt (inl tt) _
    ∙ cong (λ p → subst coHomK p (y ⌣ₖ x)) (isSetℕ _ _ (+'-comm 2 2) refl)
    ∙ transportRefl _

  commute26 : (x : coHomK 2) (y : coHomK 6) → x ⌣ₖ y ≡ y ⌣ₖ x
  commute26 x y = gradedComm'-⌣ₖ 2 6 x y ∙ -ₖ'-gen-inl-left 2 6 tt (inl tt) _
    ∙ cong (λ p → subst coHomK p (y ⌣ₖ x)) (isSetℕ _ _ (+'-comm 2 6) refl)
    ∙ transportRefl _

  commute66 : (x : coHomK 6) (y : coHomK 6) → x ⌣ₖ y ≡ y ⌣ₖ x
  commute66 x y = gradedComm'-⌣ₖ 6 6 x y ∙ -ₖ'-gen-inl-left 6 6 tt (inl tt) _
    ∙ cong (λ p → subst coHomK p (y ⌣ₖ x)) (isSetℕ _ _ (+'-comm 6 6) refl)
    ∙ transportRefl _

  vanish : PT.∥ ((a : S₊ 2) → twocube (s a) ≡ 0ₖ 6) ∥₁
  vanish = Dim.sphere 2 (λ a → twocube (s a) ≡ 0ₖ 6)
    (λ _ → isConnectedSubtr 3 3 (isConnectedPath 6 (isConnectedKn 5) _ _))

  swap : (x y : X) → terms x y ≡ terms y x
  swap x y = commₖ 8 (x ⌣ₖ twocube y) (y ⌣ₖ twocube x)

  line : (x y : X) → twocube x ≡ 0ₖ 6 → terms x y ≡ x ⌣ₖ twocube y
  line x y h = cong ((x ⌣ₖ twocube y) +ₖ_) (cong (y ⌣ₖ_) h ∙ ⌣ₖ-0ₖ 2 6 y)
    ∙ rUnitₖ 8 (x ⌣ₖ twocube y)

  negative : (x : X) → cube (-ₖ x) ≡ -ₖ cube x
  negative x = cong ((-ₖ x) ⌣ₖ_) (sym (-Distₗ 2 2 x (-ₖ x))
    ∙ cong (-ₖ_ {n = 4}) (sym (-Distᵣ 2 2 x x)) ∙ -ₖ^2 (x ⌣ₖ x))
    ∙ sym (-Distₗ 2 4 x (x ⌣ₖ x))

  sign : (x y : X) → terms (-ₖ x) y ≡ -ₖ terms x y
  sign x y = cong₂ _+ₖ_ (sym (-Distₗ 2 6 x (twocube y)))
    (cong (y ⌣ₖ_) (cong₂ _+ₖ_ (negative x) (negative x)
      ∙ sym (-distrₖ 6 (cube x) (cube x))) ∙ sym (-Distᵣ 2 6 y (twocube x)))
    ∙ sym (-distrₖ 8 (x ⌣ₖ twocube y) (y ⌣ₖ twocube x))

  pair : (x y : X) → x ⌣ₖ twocube y ≡ (cube y ⌣ₖ x) +ₖ (cube y ⌣ₖ x)
  pair x y = commute26 x (twocube y) ∙ rightDistr-⌣ₖ 6 2 (cube y) (cube y) x
