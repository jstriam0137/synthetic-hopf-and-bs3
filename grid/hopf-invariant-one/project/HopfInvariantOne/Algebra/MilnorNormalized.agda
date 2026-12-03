{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorNormalized where

-- The actual normalized Milnor polynomial complex, defined as the
-- intersection of counit-deletion kernels. The degree-49 class is a
-- nonzero class of its genuine kernel/image cohomology quotient.
-- No identification with the synthetic Steenrod Ext is assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using ([])
open import Cubical.Data.Empty using (⊥; isProp⊥)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Tactics.CommRingSolver
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorCocycle as MC
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorCodegeneracies as Deg
import HopfInvariantOne.Algebra.MilnorWordSubstitution as WS
import HopfInvariantOne.Algebra.NormalizedCofaces as NC
import HopfInvariantOne.Algebra.Cobar49Boundary as Boundary
import HopfInvariantOne.Comparison.Homology as HC

degeneracies : NC.Codegeneracies Full.A Full.cofaces
degeneracies .NC.Codegeneracies.codegeneracy n j = CP.additiveHom (Deg.codegeneracy n j)
degeneracies .NC.Codegeneracies.left-identity = Deg.left-identity
degeneracies .NC.Codegeneracies.right-identity = Deg.right-identity
degeneracies .NC.Codegeneracies.earlier = Deg.earlier
degeneracies .NC.Codegeneracies.later = Deg.later

module Normalized = NC.Construction Full.A Full.cofaces Full.double-zero degeneracies
open Normalized public using (N; d; d-squared; include; Normalized; normal; preserves-normalized)

complex : (n : ℕ) → HC.ShortComplex ℓ-zero
complex n .HC.ShortComplex.Incoming = N n
complex n .HC.ShortComplex.Middle = N (suc n)
complex n .HC.ShortComplex.Outgoing = N (suc (suc n))
complex n .HC.ShortComplex.incoming = d n
complex n .HC.ShortComplex.outgoing = d (suc n)
complex n .HC.ShortComplex.square-zero = d-squared n

module QuadrupleZero {ℓ} (R : CommRing ℓ) where
  open CommRingStr (R .snd)
  private
    zero₀ : (b c e : R .fst) → MC.quadruple R 0r b c e ≡ 0r
    zero₀ b c e = solve! R
    zero₁ : (a c e : R .fst) → MC.quadruple R a 0r c e ≡ 0r
    zero₁ a c e = solve! R
    zero₂ : (a b e : R .fst) → MC.quadruple R a b 0r e ≡ 0r
    zero₂ a b e = solve! R
    zero₃ : (a b c : R .fst) → MC.quadruple R a b c 0r ≡ 0r
    zero₃ a b c = solve! R

  annihilate : (j : F.Fin 4) (v : F.Fin 4 → R .fst) → v j ≡ 0r
    → MC.quadruple R (v F.zero) (v F.one) (v F.two) (v F.three) ≡ 0r
  annihilate F.zero v p = cong (λ z → MC.quadruple R z (v F.one) (v F.two) (v F.three)) p
    ∙ zero₀ (v F.one) (v F.two) (v F.three)
  annihilate F.one v p = cong (λ z → MC.quadruple R (v F.zero) z (v F.two) (v F.three)) p
    ∙ zero₁ (v F.zero) (v F.two) (v F.three)
  annihilate F.two v p = cong (λ z → MC.quadruple R (v F.zero) (v F.one) z (v F.three)) p
    ∙ zero₂ (v F.zero) (v F.one) (v F.three)
  annihilate F.three v p = cong (MC.quadruple R (v F.zero) (v F.one) (v F.two)) p
    ∙ zero₃ (v F.zero) (v F.one) (v F.two)

private
  module Source = CF.CharacteristicTwo (Full.C 4) (Full.two-zero 4)
  module Target = CF.CharacteristicTwo (Full.C 3) (Full.two-zero 3)

  exponent : F.Fin 4 → ℕ
  exponent F.zero = 0
  exponent (F.suc _) = 4

  factor : F.Fin 4 → Full.C 4 .fst
  factor s = Source.frobenius (exponent s) (M.Four.ξ s 1)

  deleted-generator : (j : F.Fin 4)
    → Deg.codegeneracy 3 j .fst (M.Four.ξ j 1) ≡ CommRingStr.0r (Full.C 3 .snd)
  deleted-generator j = WS.Substitution.ξ-image (Deg.deleteWord j) j 1
    ∙ cong (λ w → WS.InSlots.wordValue (F.Fin 3) w 1) (Deg.delete-self j)

  deleted-factor : (j : F.Fin 4)
    → Deg.codegeneracy 3 j .fst (factor j) ≡ CommRingStr.0r (Full.C 3 .snd)
  deleted-factor j = CF.HomPowers.preserves-frobenius (Deg.codegeneracy 3 j)
      (exponent j) (M.Four.ξ j 1)
    ∙ cong (Target.frobenius (exponent j)) (deleted-generator j)
    ∙ IsCommRingHom.pres0 (Target.frobeniusHom (exponent j) .snd)

target-normalized : Normalized 4 MC.target
target-normalized j =
  sym (cong (Deg.codegeneracy 3 j .fst) (MC.frobeniusWord-as-powers 0 4 4 4))
  ∙ MC.quadruple-image (Deg.codegeneracy 3 j) (factor F.zero) (factor F.one) (factor F.two) (factor F.three)
  ∙ QuadrupleZero.annihilate (Full.C 3) j
      (λ s → Deg.codegeneracy 3 j .fst (factor s)) (deleted-factor j)

normalizedTarget : N 4 .fst
normalizedTarget = MC.target , funExt target-normalized

target-closed : d 4 .fst normalizedTarget ≡ AbGroupStr.0g (N 5 .snd)
target-closed = kerGroup≡ (Normalized.tests 5) (Full.d₄-agrees MC.target ∙ MC.target-is-cocycle)

module H = HC.Construction (complex 3)

Cohomology⁴ : AbGroup ℓ-zero
Cohomology⁴ = H.Homology

targetCycle : H.Cycles .fst
targetCycle = normalizedTarget , target-closed

targetClass : Cohomology⁴ .fst
targetClass = H.class targetCycle

target-class-nonzero : targetClass ≡ H.Hg.0g → ⊥
target-class-nonzero equality = PT.rec isProp⊥
  (λ { (p , boundary) → Boundary.target-not-any-boundary (p .fst)
    (sym (Full.d₃-agrees (p .fst)) ∙ cong (λ z → z .fst .fst) boundary) })
  (H.class-zero→image targetCycle equality)
