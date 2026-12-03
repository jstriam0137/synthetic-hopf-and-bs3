{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorProductNonvanishing where

-- The actual product of the normalized one-cobar classes h₀,h₄,h₄,h₄
-- is the previously separated nonzero degree-four cohomology class.
-- This names a genuine product in normalized Milnor cobar cohomology;
-- identification with synthetic Steenrod Ext remains a separate task.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Empty using (⊥)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorCocycle as MC
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorConcatenation as Concat
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorGenerators as G
import HopfInvariantOne.Algebra.MilnorCohomologyProduct as Product

module Frob (n : ℕ) = CF.Powers (Full.C n)
module R (n : ℕ) = CommRingStr (Full.C n .snd)
module One = M.Slots (F.Fin 1)
module Two = M.Slots (F.Fin 2)
module Three = M.Slots (F.Fin 3)
module Four = M.Slots (F.Fin 4)

word₂ : ℕ → ℕ → Full.C 2 .fst
word₂ i j = Concat.concatenate 1 1 (G.h i) (G.h j)

word₃ : ℕ → ℕ → ℕ → Full.C 3 .fst
word₃ i j k = Concat.concatenate 2 1 (word₂ i j) (G.h k)

word₄ : ℕ → ℕ → ℕ → ℕ → Full.C 4 .fst
word₄ i j k l = Concat.concatenate 3 1 (word₃ i j k) (G.h l)

word₂-image : (i j : ℕ)
  → word₂ i j ≡ R._·_ 2 (Frob.frobenius 2 i (Two.ξ F.zero 1)) (Frob.frobenius 2 j (Two.ξ F.one 1))
word₂-image i j = cong₂ (R._·_ 2)
  (CF.HomPowers.preserves-frobenius (Concat.leftHom 1 1) i (One.ξ F.zero 1))
  (CF.HomPowers.preserves-frobenius (Concat.rightHom 1 1) j (One.ξ F.zero 1))

word₃-image : (i j k : ℕ)
  → word₃ i j k ≡ R._·_ 3
      (R._·_ 3 (Frob.frobenius 3 i (Three.ξ F.zero 1)) (Frob.frobenius 3 j (Three.ξ F.one 1)))
      (Frob.frobenius 3 k (Three.ξ F.two 1))
word₃-image i j k = cong (λ z → Concat.concatenate 2 1 z (G.h k)) (word₂-image i j)
  ∙ cong₂ (R._·_ 3)
      (IsCommRingHom.pres· (Concat.leftHom 2 1 .snd)
        (Frob.frobenius 2 i (Two.ξ F.zero 1)) (Frob.frobenius 2 j (Two.ξ F.one 1))
       ∙ cong₂ (R._·_ 3)
          (CF.HomPowers.preserves-frobenius (Concat.leftHom 2 1) i (Two.ξ F.zero 1))
          (CF.HomPowers.preserves-frobenius (Concat.leftHom 2 1) j (Two.ξ F.one 1)))
      (CF.HomPowers.preserves-frobenius (Concat.rightHom 2 1) k (One.ξ F.zero 1))

word₄-image : (i j k l : ℕ) → word₄ i j k l ≡ MC.frobeniusWord i j k l
word₄-image i j k l = cong (λ z → Concat.concatenate 3 1 z (G.h l)) (word₃-image i j k)
  ∙ cong₂ (R._·_ 4)
      (IsCommRingHom.pres· (Concat.leftHom 3 1 .snd)
        (R._·_ 3 (Frob.frobenius 3 i (Three.ξ F.zero 1)) (Frob.frobenius 3 j (Three.ξ F.one 1)))
        (Frob.frobenius 3 k (Three.ξ F.two 1))
       ∙ cong₂ (R._·_ 4)
          (IsCommRingHom.pres· (Concat.leftHom 3 1 .snd)
            (Frob.frobenius 3 i (Three.ξ F.zero 1)) (Frob.frobenius 3 j (Three.ξ F.one 1))
           ∙ cong₂ (R._·_ 4)
              (CF.HomPowers.preserves-frobenius (Concat.leftHom 3 1) i (Three.ξ F.zero 1))
              (CF.HomPowers.preserves-frobenius (Concat.leftHom 3 1) j (Three.ξ F.one 1)))
          (CF.HomPowers.preserves-frobenius (Concat.leftHom 3 1) k (Three.ξ F.two 1)))
      (CF.HomPowers.preserves-frobenius (Concat.rightHom 3 1) l (One.ξ F.zero 1))

module P₁₁ = Product.Construction 0 0
module P₂₁ = Product.Construction 1 0
module P₃₁ = Product.Construction 2 0

word₂Cycle : ℕ → ℕ → Product.H.Cycles 1 .fst
word₂Cycle i j = P₁₁.cycleProduct (G.h-cycle i) (G.h-cycle j)

word₃Cycle : ℕ → ℕ → ℕ → Product.H.Cycles 2 .fst
word₃Cycle i j k = P₂₁.cycleProduct (word₂Cycle i j) (G.h-cycle k)

word₄Cycle : ℕ → ℕ → ℕ → ℕ → Product.H.Cycles 3 .fst
word₄Cycle i j k l = P₃₁.cycleProduct (word₃Cycle i j k) (G.h-cycle l)

target-cycle-agrees : word₄Cycle 0 4 4 4 ≡ MN.targetCycle
target-cycle-agrees = MN.H.cycle≡ (kerGroup≡ (MN.Normalized.tests 4)
  (word₄-image 0 4 4 4 ∙ MC.frobeniusWord-as-powers 0 4 4 4))

h₀h₄³ : Product.Cohomology⁺ 3 .fst
h₀h₄³ = Product.product 2 0
  (Product.product 1 0 (Product.product 0 0 (G.h-class 0) (G.h-class 4)) (G.h-class 4)) (G.h-class 4)

target-product-class : h₀h₄³ ≡ MN.targetClass
target-product-class = cong MN.H.class target-cycle-agrees

h₀h₄³-nonzero : h₀h₄³ ≡ MN.H.Hg.0g → ⊥
h₀h₄³-nonzero equality = MN.target-class-nonzero (sym target-product-class ∙ equality)
