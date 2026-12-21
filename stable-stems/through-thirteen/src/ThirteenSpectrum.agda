{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThirteenSpectrum where

-- All inputs live in the same section of the sphere spectrum.
-- The whole left action of ν in degree ten equals that of α₁.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (G; class; from-base)
open SpectrumCharts.Products using (image)
open import SpectrumPairings using (module Pair; read; read-class)
open import ThirteenAlphaBeta using (αβ; product)
open import LowProducts using (ν)
open import TenthMarks using (β₁)
open import ThirteenImage using (ν-action; equivalent)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isSetGroupHom; compGroupHom)
import BetaOne as B

module Pairing = Pair 16 26 (S₊∙ 15) (read 3 10 10) (read 10 3 5) (from-base 13 0)
α = class 3 10 (B.α₁ 0)
β = image 10 3 β₁
hopf = class 3 10 (ν 0)
mark = image 13 0 αβ

private
  abstract
    alpha : (k : ℕ) → ∣ Stem.suspend 3 (B.α₁ 0) k ∣₂ ≡ ∣ B.α₁ k ∣₂
    alpha zero = refl
    alpha (suc k) = cong (fst (fst (Stem.step 3 k))) (alpha k) ∙ B.step k

    evaluate : (a : fst (G 3 10)) (u : S₊∙ 18 →∙ S₊∙ 15)
      → fst (fst (read 3 10 10)) a ≡ ∣ u ∣₂ → (x : fst (Stem.G 10 0))
      → Pairing.product a (image 10 3 x) ≡
        image 13 0 (fst (π'∘∙Hom 27 u) (fst (fst (Stem.stabilize 10 6)) x))
    evaluate a u t x = Pairing.agrees a (image 10 3 x)
      ∙ cong (image 13 0) (cong₂ (λ g y → fst (post g) y) t
        (cong (fst (fst (Stem.stabilize 10 5))) (retEq (fst (from-base 10 3)) x)))
      where
        post : fst (Stem.G 3 10) → GroupHom (Stem.G 10 5) (Stem.G 13 0)
        post = Cubical.HITs.SetTruncation.rec isSetGroupHom
          (λ (f : S₊∙ 18 →∙ S₊∙ 15) → compGroupHom
            (suspMapπ'Hom {A = S₊∙ 17} 26) (π'∘∙Hom 27 f))

abstract
  alpha-action : (x : fst (Stem.G 10 0)) → Pairing.product α (image 10 3 x) ≡ image 13 0 (fst product x)
  alpha-action = evaluate α (B.α₁ 10) (read-class 3 10 10 (B.α₁ 0) ∙ alpha 10)

  hopf-action : (x : fst (Stem.G 10 0)) → Pairing.product hopf (image 10 3 x) ≡ image 13 0 (fst product x)
  hopf-action x = evaluate hopf (ν 10) (read-class 3 10 10 (ν 0)) x ∙ cong (image 13 0) (equivalent x)

  alpha-beta : Pairing.product α β ≡ mark
  alpha-beta = alpha-action β₁

  nu-beta : Pairing.product hopf β ≡ mark
  nu-beta = hopf-action β₁
