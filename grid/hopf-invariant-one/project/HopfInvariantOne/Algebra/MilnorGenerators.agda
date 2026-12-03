{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorGenerators where

-- Actual named one-cobar generators in normalized polynomial cohomology.
-- Each h_j is nonzero. This does not claim the still-unproved assertion
-- that it spans the entire line in its internal degree.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty using (⊥; isProp⊥)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Tactics.CommRingSolver
import Cubical.Algebra.CommRing.Polynomials.Typevariate.UniversalProperty as U
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorCocycle as MC
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorCodegeneracies as Deg
import HopfInvariantOne.Algebra.MilnorWordSubstitution as WS
import HopfInvariantOne.Algebra.MilnorNormalized as Norm
import HopfInvariantOne.Comparison.Homology as HC

module One = M.Slots (F.Fin 1)
module Two = M.Slots (F.Fin 2)
module F⁰ = CF.CharacteristicTwo (Full.C 0) (Full.two-zero 0)
module F¹ = CF.CharacteristicTwo (Full.C 1) (Full.two-zero 1)
module F² = CF.CharacteristicTwo (Full.C 2) (Full.two-zero 2)
module R¹ = CommRingStr (Full.C 1 .snd)
module R² = CommRingStr (Full.C 2 .snd)

h : ℕ → Full.C 1 .fst
h j = F¹.frobenius j (One.ξ F.zero 1)

private
  primitive-cancellation : ∀ {ℓ} (R : CommRing ℓ)
    (two-zero : let open CommRingStr (R .snd) in 1r + 1r ≡ 0r)
    (a b : R .fst)
    → let open CommRingStr (R .snd) in b + ((a + b) + (a + 0r)) ≡ 0r
  primitive-cancellation R two-zero a b = rearrange
    ∙ CF.CharacteristicTwo.double-zero R two-zero (a + b)
    where
    open CommRingStr (R .snd)
    rearrange : b + ((a + b) + (a + 0r)) ≡ (a + b) + (a + b)
    rearrange = solve! R

  left-image : (j : ℕ) → Full.face 1 F.zero .fst (h j) ≡ F².frobenius j (Two.ξ F.one 1)
  left-image j = CF.HomPowers.preserves-frobenius (Full.face 1 F.zero) j (One.ξ F.zero 1)

  right-image : (j : ℕ) → Full.face 1 F.two .fst (h j) ≡ F².frobenius j (Two.ξ F.zero 1)
  right-image j = CF.HomPowers.preserves-frobenius (Full.face 1 F.two) j (One.ξ F.zero 1)

  middle-image : (j : ℕ) → Full.face 1 F.one .fst (h j)
    ≡ F².frobenius j (Two.ξ F.zero 1) R².+ F².frobenius j (Two.ξ F.one 1)
  middle-image j = CF.HomPowers.preserves-frobenius (Full.face 1 F.one) j (One.ξ F.zero 1)
    ∙ cong (F².frobenius j) (MC.SlotInterpretation.delta-ξ₁ (F.Fin 2) F.zero F.one)
    ∙ F².frobenius-additive j (Two.ξ F.zero 1) (Two.ξ F.one 1)

h-is-cocycle : (j : ℕ) → Full.d 1 .fst (h j) ≡ R².0r
h-is-cocycle j =
  (λ t → left-image j t R².+ (middle-image j t R².+ (right-image j t R².+ R².0r)))
  ∙ primitive-cancellation (Full.C 2) (Full.two-zero 2)
      (F².frobenius j (Two.ξ F.zero 1)) (F².frobenius j (Two.ξ F.one 1))

h-normalized : (j : ℕ) → Norm.Normalized 1 (h j)
h-normalized j F.zero =
  CF.HomPowers.preserves-frobenius (Deg.codegeneracy 0 F.zero) j (One.ξ F.zero 1)
  ∙ IsCommRingHom.pres0 (F⁰.frobeniusHom j .snd)

-- There are no nonzero incoming degree-zero boundaries, including on
-- the coefficient and ring-law constructors of the free polynomial HIT.
private
  zero-faces-agree : (p : Full.C 0 .fst)
    → Full.face 0 F.zero .fst p ≡ Full.face 0 F.one .fst p
  zero-faces-agree = CP.hom-agreement (Full.face 0 F.zero) (Full.face 0 F.one)
    (λ _ → refl) (λ { (() , n) })

d₀-zero : (p : Full.C 0 .fst) → Full.d 0 .fst p ≡ R¹.0r
d₀-zero p = cong (R¹._+_ (Full.face 0 F.zero .fst p))
  (R¹.+IdR (Full.face 0 F.one .fst p) ∙ sym (zero-faces-agree p))
  ∙ F¹.double-zero (Full.face 0 F.zero .fst p)

evaluation : CommRingHom (Full.C 1) BoolCR
evaluation = U.inducedHom BoolCR (idCommRingHom BoolCR) (λ _ → true)

detect-h : (j : ℕ) → evaluation .fst (h j) ≡ true
detect-h j = CF.HomPowers.preserves-frobenius evaluation j (One.ξ F.zero 1)
  ∙ CF.Powers.frobenius-one BoolCR j

h-nonzero : (j : ℕ) → h j ≡ R¹.0r → ⊥
h-nonzero j equality = false≢true
  (sym (IsCommRingHom.pres0 (evaluation .snd)) ∙ sym (cong (evaluation .fst) equality) ∙ detect-h j)

normalized-h : ℕ → Norm.N 1 .fst
normalized-h j = h j , funExt (h-normalized j)

normalized-h-closed : (j : ℕ)
  → Norm.d 1 .fst (normalized-h j) ≡ AbGroupStr.0g (Norm.N 2 .snd)
normalized-h-closed j = kerGroup≡ (Norm.Normalized.tests 2) (h-is-cocycle j)

module H = HC.Construction (Norm.complex 0)

h-cycle : ℕ → H.Cycles .fst
h-cycle j = normalized-h j , normalized-h-closed j

h-class : ℕ → H.Homology .fst
h-class j = H.class (h-cycle j)

h-class-nonzero : (j : ℕ) → h-class j ≡ H.Hg.0g → ⊥
h-class-nonzero j equality = PT.rec isProp⊥
  (λ { (p , boundary) → h-nonzero j
    (sym (cong (λ z → z .fst .fst) boundary) ∙ d₀-zero (p .fst)) })
  (H.class-zero→image (h-cycle j) equality)
