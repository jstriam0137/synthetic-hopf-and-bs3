{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CubePairing where

-- A pairing into a loop space of exponent three is trivial if
-- it vanishes against the Euler cube in its first variable.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws using (rightDistr-⌣ₖ; 0ₖ-⌣ₖ)
open import StemSeven.LoopCoefficient using (triple)
open import StemSeven.CubeGenerator using (X)
open import StemSeven.CubeQuotient using (chart)
import StemSeven.ReductionValues as R

module In (V : Pointed₀) (red : coHomK 12 → pt V ≡ pt V)
  (add : (x y : coHomK 12) → red (x +ₖ y) ≡ red x ∙ red y)
  (kill : (x : coHomK 12) → red (triple x) ≡ refl)
  (zero : red (0ₖ 12) ≡ refl) (v : X → coHomK 6) where
  private
    W : Pointed₀
    W = (X → typ V) , (λ _ → pt V)
    h : coHomK 6 → pt W ≡ pt W
    h u i y = red (u ⌣ₖ v y) i
    plus : (x y : coHomK 6) → h (x +ₖ y) ≡ h x ∙ h y
    plus x y i j t = (cong red (rightDistr-⌣ₖ 6 6 x y (v t))
      ∙ add (x ⌣ₖ v t) (y ⌣ₖ v t)) i j
    nil : (x : coHomK 6) → h (triple x) ≡ refl
    nil x i j t = (cong red (rightDistr-⌣ₖ 6 6 x (x +ₖ x) (v t)
      ∙ cong ((x ⌣ₖ v t) +ₖ_) (rightDistr-⌣ₖ 6 6 x x (v t))) ∙ kill (x ⌣ₖ v t)) i j
    z : h (0ₖ 6) ≡ refl
    z i j t = (cong red (0ₖ-⌣ₖ 6 6 (v t)) ∙ zero) i j
    module A (g : X → coHomK 6) = R.At X 6 W h plus nil z chart g v

  abstract
    all : fst (fst chart) ST.∣ v ∣₂ ≡ pos 1 →
      ((x y : X) → red (v x ⌣ₖ v y) ≡ refl) → (g : X → coHomK 6) →
      T.∥ ((x y : X) → red (g x ⌣ₖ v y) ≡ refl) ∥₁
    all unit p g = T.map choose (A.classify g unit)
      where
      choose : A.Cases g → (x y : X) → red (g x ⌣ₖ v y) ≡ refl
      choose (inl a) x y i j = a x i j y
      choose (inr (inl a)) x y = (λ i j → a x i j y) ∙ p x y
      choose (inr (inr a)) x y = (λ i j → a x i j y) ∙ cong sym (p x y)
