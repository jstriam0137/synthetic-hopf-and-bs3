{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayBigradedFirstDifferential where

-- The genuine internal-degree preserving first differential on the normalized May first
-- page. It is obtained from the explicit additive splitting of the
-- filtration quotient. Its square is a proved cochain homotopy and
-- therefore zero on the actual cohomology quotients.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Order using (≤-sucℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MilnorBigraded as Internal
import HopfInvariantOne.Algebra.MayBigradedSlices as Slices
import HopfInvariantOne.Algebra.SplitFilteredConnecting as Connecting

module InDegree (degree : ℕ) where
  private
    module F = May.InDegree.Filtration degree
    module G = May.InDegree.Associated degree

  filtered-double-zero : (p n : ℕ) (x : F.Filtered p n .fst)
    → AbGroupStr._+_ (F.Filtered p n .snd) x x ≡ AbGroupStr.0g (F.Filtered p n .snd)
  filtered-double-zero p n x = kerGroup≡ (F.discard p n)
    (kerGroup≡ (Internal.discard degree n) (kerGroup≡ (MN.Normalized.tests n) (Full.double-zero n (x .fst .fst .fst))))

  module AtWeight (p : ℕ) where
    module S (n : ℕ) = Slices.Positive degree p n
    module Bg (n : ℕ) = AbGroupStr (F.Filtered (suc p) n .snd)

    section : (n : ℕ) → AbGroupHom (G.Gr (suc p) n) (F.Filtered (suc p) n)
    section n = compGroupHom (S.Result.quotientProjectHom n) (S.section n)

    remainder : (n : ℕ) → AbGroupHom (F.Filtered (suc p) n) (F.Filtered p n)
    remainder n .fst = S.lower n
    remainder n .snd = makeIsGroupHom λ x y → S.stage-ext n
      (cong (λ z → z .fst .fst) (IsGroupHom.pres· (S.Q.lowerProjection n .snd) (S.forget n (suc p) .fst x) (S.forget n (suc p) .fst y)))

    private
      include-mono : (n : ℕ) (x y : F.Filtered p n .fst)
        → G.lowerInclusion (suc p) n .fst x ≡ G.lowerInclusion (suc p) n .fst y → x ≡ y
      include-mono n x y path = kerGroup≡ (F.discard p n) (cong fst path)

      minus-self : (n : ℕ) (x : F.Filtered (suc p) n .fst) → Bg.-_ n x ≡ x
      minus-self n x = sym (GroupTheory.invUniqueR (AbGroup→Group (F.Filtered (suc p) n))
        (filtered-double-zero (suc p) n x))

      decomposition : (n : ℕ) (x : F.Filtered (suc p) n .fst)
        → G.lowerInclusion (suc p) n .fst (remainder n .fst x)
          ≡ Bg._+_ n x (section n .fst (G.Quotient.class (suc p) n x))
      decomposition n x = S.decomposition n x
        ∙ cong (Bg._+_ n x) (minus-self n (section n .fst (G.Quotient.class (suc p) n x)))

    module Engine = Connecting.Construction (F.Filtered p) (F.Filtered (suc p)) (G.Gr (suc p))
      (F.d p) (F.d (suc p)) (G.d (suc p)) (F.d-squared (suc p)) (G.d-squared (suc p))
      (G.lowerInclusion (suc p)) (G.Quotient.classHom (suc p)) section remainder include-mono
      (F.enlarge-d p (suc p) ≤-sucℕ)
      (λ n x → sym (G.d-on-class (suc p) n x)) (S.Result.section-project) decomposition
      (filtered-double-zero (suc p))
    open Engine public using (connecting; connecting-image; connecting-chain; connecting-after-quotient)

  step : (p n : ℕ) → AbGroupHom (G.Gr (suc p) n) (G.Gr p (suc n))
  step p n = compGroupHom (AtWeight.connecting p n) (G.Quotient.classHom p (suc n))

  step-chain : (p n : ℕ) (x : G.Gr (suc p) n .fst)
    → step p (suc n) .fst (G.d (suc p) n .fst x) ≡ G.d p (suc n) .fst (step p n .fst x)
  step-chain p n x = cong (G.Quotient.class p (suc (suc n))) (sym (AtWeight.connecting-chain p n x))
    ∙ sym (G.d-on-class p (suc n) (AtWeight.connecting p n .fst x))

  chainMap : (p n : ℕ) → HC.ChainMap (G.complex (suc p) n) (G.complex p (suc n))
  chainMap p n .HC.ChainMap.onIncoming = step p n
  chainMap p n .HC.ChainMap.onMiddle = step p (suc n)
  chainMap p n .HC.ChainMap.onOutgoing = step p (suc (suc n))
  chainMap p n .HC.ChainMap.incoming-square = step-chain p n
  chainMap p n .HC.ChainMap.outgoing-square = step-chain p (suc n)

  module Induced (p n : ℕ) = HC.Induced (chainMap p n)

  d₁ : (p n : ℕ) → AbGroupHom (G.FirstPagePositive (suc p) n) (G.FirstPagePositive p (suc n))
  d₁ = Induced.onHomologyHom

  homotopy : (p n : ℕ) → AbGroupHom (G.Gr (suc (suc p)) n) (G.Gr p (suc n))
  homotopy p n = compGroupHom
    (compGroupHom (AtWeight.connecting (suc p) n) (AtWeight.remainder p (suc n)))
    (G.Quotient.classHom p (suc n))

  step-squared-homotopy : (p n : ℕ) (x : G.Gr (suc (suc p)) n .fst)
    → step p (suc n) .fst (step (suc p) n .fst x)
      ≡ AbGroupStr._+_ (G.Gr p (suc (suc n)) .snd)
          (homotopy p (suc n) .fst (G.d (suc (suc p)) n .fst x))
          (G.d p (suc n) .fst (homotopy p n .fst x))
  step-squared-homotopy p n x =
    cong (G.Quotient.class p (suc (suc n)))
      (AtWeight.connecting-after-quotient p (suc n) (AtWeight.connecting (suc p) n .fst x))
    ∙ IsGroupHom.pres· (G.Quotient.classHom p (suc (suc n)) .snd)
        (AtWeight.remainder p (suc (suc n)) .fst
          (F.d (suc p) (suc n) .fst (AtWeight.connecting (suc p) n .fst x)))
        (F.d p (suc n) .fst (AtWeight.remainder p (suc n) .fst (AtWeight.connecting (suc p) n .fst x)))
    ∙ cong₂ (AbGroupStr._+_ (G.Gr p (suc (suc n)) .snd))
        (cong (λ z → G.Quotient.class p (suc (suc n)) (AtWeight.remainder p (suc (suc n)) .fst z))
          (AtWeight.connecting-chain (suc p) n x))
        (sym (G.d-on-class p (suc n)
          (AtWeight.remainder p (suc n) .fst (AtWeight.connecting (suc p) n .fst x))))

  step-squared-on-cycle : (p n : ℕ) (x : G.Gr (suc (suc p)) n .fst)
    → G.d (suc (suc p)) n .fst x ≡ G.Quotient.Qg.0g (suc (suc p)) (suc n)
    → step p (suc n) .fst (step (suc p) n .fst x)
      ≡ G.d p (suc n) .fst (homotopy p n .fst x)
  step-squared-on-cycle p n x closed = step-squared-homotopy p n x
    ∙ cong (λ z → AbGroupStr._+_ (G.Gr p (suc (suc n)) .snd) z
        (G.d p (suc n) .fst (homotopy p n .fst x)))
        (cong (homotopy p (suc n) .fst) closed ∙ IsGroupHom.pres1 (homotopy p (suc n) .snd))
    ∙ G.Quotient.Qg.+IdL p (suc (suc n)) _

  module Square (p n : ℕ) where
    module A = G.Cohomology (suc (suc p)) n
    module T = G.Cohomology p (suc (suc n))

    on-cycle : (x : A.Cycles .fst)
      → d₁ p (suc n) .fst (d₁ (suc p) n .fst (A.class x)) ≡ T.Hg.0g
    on-cycle x = T.image→class-zero
      (Induced.onCycles p (suc n) (Induced.onCycles (suc p) n x))
      PT.∣ homotopy p (suc n) .fst (x .fst) ,
        T.cycle≡ (sym (step-squared-on-cycle p (suc n) (x .fst) (x .snd))) ∣₁

  d₁-squared : (p n : ℕ) (x : G.FirstPagePositive (suc (suc p)) n .fst)
    → d₁ p (suc n) .fst (d₁ (suc p) n .fst x) ≡ G.Cohomology.Hg.0g p (suc (suc n))
  d₁-squared p n = SQ.elimProp (λ _ → G.Cohomology.Hg.is-set p (suc (suc n)) _ _) (Square.on-cycle p n)
