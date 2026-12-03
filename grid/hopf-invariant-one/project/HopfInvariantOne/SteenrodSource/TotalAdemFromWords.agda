{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.TotalAdemFromWords where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat.Order.Inductive using (_<ᵗ_; ≤ᵗ→≤)
open import Cubical.Data.Sigma
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂; half)
import HopfInvariantOne.Algebra.PrimaryAdem as Primary
import HopfInvariantOne.Algebra.AdemFromMaster as Finite
import HopfInvariantOne.Algebra.FiniteSumHom as HomSum
open import HopfInvariantOne.SteenrodSource.CoefficientWords
open import HopfInvariantOne.SteenrodSource.WordIdentityDescent using (sumBelowₖ)
open import HopfInvariantOne.SteenrodSource.QuadraticBinomial using (scaleₖ)
import HopfInvariantOne.SteenrodSource.TotalCoefficientWords as Words
import HopfInvariantOne.SteenrodSource.TotalSquares as Total

CoefficientAdem : Type₀
CoefficientAdem = (N a b : ℕ) → a <ᵗ 2 · b → (x : EM ℤ/2 N)
  → W N (N + (a + b)) b x
    ≡ sumBelowₖ (N + (a + b)) (suc (half a)) (λ j →
        scaleₖ (N + (a + b)) (choose₂ (b ∸ suc j) (a ∸ (2 · j)))
          (W N (N + (a + b)) j x))

private
  half-bounded : (a : ℕ) → half a ≤ a
  half-bounded zero = 0 , refl
  half-bounded (suc zero) = zero-≤
  half-bounded (suc (suc a)) = suc-≤-suc (≤-trans (half-bounded a) (1 , refl))

-- This module is the explicit bridge from an actual coefficient theorem
-- to the existing particular total operations. Its argument is discharged
-- separately by the master-coefficient calculation; it is not an axiom.
module Construction {ℓ} (A : Type ℓ) (coefficient-Adem : CoefficientAdem) where
  module T = Total.Construction A
  module Wd = Words.Construction A
  module P = Primary.Additive T.total
  module F = Finite.Construction T.total
  module H = HomSum.Construction T.total T.total

  weights : ℕ → ℕ → ℕ → Bool
  weights a b j = choose₂ (b ∸ suc j) (a ∸ (2 · j))

  terms : (a b : ℕ) → ℕ → AbGroupHom T.total T.total
  terms a b j = compGroupHom (T.Sq j) (T.Sq ((a + b) ∸ j))

  rhs : (a b : ℕ) → AbGroupHom T.total T.total
  rhs a b = H.weighted (suc (half a)) (weights a b) (terms a b)

  abstract
    on-representative : (N a b : ℕ) → a <ᵗ 2 · b → (f : A → EM ℤ/2 N)
      → T.Sq a .fst (T.Sq b .fst (Wd.rep N f))
        ≡ P.sumBelow (suc (half a)) (λ j → P.scale (weights a b j)
            (T.Sq ((a + b) ∸ j) .fst (T.Sq j .fst (Wd.rep N f))))
    on-representative N a b admissible f = Wd.Sq-word N a b f
      ∙ cong (Wd.rep (N + (a + b))) (funExt λ x → coefficient-Adem N a b admissible (f x))
      ∙ Wd.rep-weighted-sum (N + (a + b)) (suc (half a)) (weights a b)
          (λ j x → W N (N + (a + b)) j (f x))
      ∙ F.sum-cong-bounded (suc (half a))
          (λ j → P.scale (weights a b j) (Wd.rep (N + (a + b)) (λ x → W N (N + (a + b)) j (f x))))
          (λ j → P.scale (weights a b j) (T.Sq ((a + b) ∸ j) .fst (T.Sq j .fst (Wd.rep N f))))
          (λ j bound → cong (P.scale (weights a b j))
            (sym (Wd.Sq-complementary-word N (a + b) j
              (≤-trans (≤ᵗ→≤ {n = j} {m = half a} bound)
                (≤-trans (half-bounded a) (≤SumLeft {n = a} {k = b}))) f)))

    on-component : (N a b : ℕ) → a <ᵗ 2 · b → (u : coHom N ℤ/2 A)
      → T.Sq a .fst (T.Sq b .fst (T.ι N u)) ≡ rhs a b .fst (T.ι N u)
    on-component N a b admissible = ST.elim
      (λ _ → isProp→isSet (AbGroupStr.is-set (T.total .snd) _ _))
      (λ f → on-representative N a b admissible f
        ∙ sym (H.weighted-evaluation (suc (half a)) (weights a b) (terms a b) (Wd.rep N f)))

    total-Adem : (a b : ℕ) → a <ᵗ 2 · b → (x : T.total .fst)
      → T.Sq a .fst (T.Sq b .fst x)
        ≡ P.sumBelow (suc (half a)) (λ j → P.scale (weights a b j)
            (T.Sq ((a + b) ∸ j) .fst (T.Sq j .fst x)))
    total-Adem a b admissible x = T.Operations.H.hom-agreement T.total
      (compGroupHom (T.Sq b) (T.Sq a)) (rhs a b)
      (λ N u → on-component N a b admissible u) x
      ∙ H.weighted-evaluation (suc (half a)) (weights a b) (terms a b) x

  laws : T.RemainingLaws
  laws .Primary.AdemLaws.adem = total-Adem

  action : Primary.SquareAction T.total
  action = T.action laws
