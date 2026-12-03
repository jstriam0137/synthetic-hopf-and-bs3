{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayBigraded where

-- The actual normalized May filtration in every exact internal degree,
-- its associated graded differential and genuine first-page cohomology.
-- Both integer gradings and the May filtration are now literal indices
-- of checked groups; no Ext or edge-page comparison is assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-sucℕ)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Unit using (UnitAbGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorNormalized as Normalized
import HopfInvariantOne.Algebra.MilnorBigraded as Bigraded
import HopfInvariantOne.Algebra.MayFiltration as Weight
import HopfInvariantOne.Algebra.MayCoproductFiltration as May
import HopfInvariantOne.Comparison.QuotientImage as QI
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.ImageQuotientMap as IQM

module W (n : ℕ) = Weight.Construction n

module InDegree (degree : ℕ) where
  module Filtration where
    forget : (n : ℕ) → AbGroupHom (Bigraded.N degree n) (Full.A n)
    forget n = compGroupHom (Bigraded.include degree n) (Normalized.include n)

    discard : (p n : ℕ) → AbGroupHom (Bigraded.N degree n) (Full.A n)
    discard p n = compGroupHom (forget n) (W.Level.discard n p)

    Filtered : ℕ → ℕ → AbGroup ℓ-zero
    Filtered p n = Group→AbGroup (kerGroup (discard p n))
      (λ x y → kerGroup≡ (discard p n) (AbGroupStr.+Comm (Bigraded.N degree n .snd) (x .fst) (y .fst)))

    include : (p n : ℕ) → AbGroupHom (Filtered p n) (Bigraded.N degree n)
    include p n = fst , makeIsGroupHom (λ _ _ → refl)

    asFiltered : (p n : ℕ) → AbGroupHom (Filtered p n) (W.Filtered n p)
    asFiltered p n .fst x = x .fst .fst .fst , x .snd
    asFiltered p n .snd = makeIsGroupHom λ x y → kerGroup≡ (W.Level.discard n p) refl

    d : (p n : ℕ) → AbGroupHom (Filtered p n) (Filtered p (suc n))
    d p n .fst x = Bigraded.d degree n .fst (x .fst) ,
      (cong (W.Level.discard (suc n) p .fst) (sym (May.d-underlying p n (asFiltered p n .fst x)))
       ∙ May.d p n .fst (asFiltered p n .fst x) .snd)
    d p n .snd = makeIsGroupHom λ x y → kerGroup≡ (discard p (suc n))
      (IsGroupHom.pres· (Bigraded.d degree n .snd) (x .fst) (y .fst))

    d-squared : (p n : ℕ) (x : Filtered p n .fst)
      → d p (suc n) .fst (d p n .fst x) ≡ AbGroupStr.0g (Filtered p (suc (suc n)) .snd)
    d-squared p n x = kerGroup≡ (discard p (suc (suc n))) (Bigraded.d-squared degree n (x .fst))

    d-underlying : (p n : ℕ) (x : Filtered p n .fst)
      → include p (suc n) .fst (d p n .fst x) ≡ Bigraded.d degree n .fst (include p n .fst x)
    d-underlying p n x = refl

    enlarge : (p q : ℕ) → p ≤ q → (n : ℕ) → AbGroupHom (Filtered p n) (Filtered q n)
    enlarge p q le n .fst x = x .fst , W.enlarge n p q le .fst (asFiltered p n .fst x) .snd
    enlarge p q le n .snd = makeIsGroupHom λ x y → kerGroup≡ (discard q n) refl

    enlarge-d : (p q : ℕ) (le : p ≤ q) (n : ℕ) (x : Filtered p n .fst)
      → enlarge p q le (suc n) .fst (d p n .fst x) ≡ d q n .fst (enlarge p q le n .fst x)
    enlarge-d p q le n x = kerGroup≡ (discard q (suc n)) refl

    Bounded : (n : ℕ) → Bigraded.N degree n .fst → Type₀
    Bounded n x = PT.∥ Σ[ p ∈ ℕ ] Σ[ y ∈ Filtered p n .fst ] (y .fst ≡ x) ∥₁

    exhaustive : (n : ℕ) (x : Bigraded.N degree n .fst) → Bounded n x
    exhaustive n x = PT.map (λ { (p , y , equal) → p ,
      (x , cong (W.Level.discard n p .fst) (sym equal) ∙ y .snd) , refl })
      (W.exhaustive n (x .fst .fst))

  module Associated where
    module F = Filtration

    Lower : ℕ → ℕ → AbGroup ℓ-zero
    Lower zero n = UnitAbGroup
    Lower (suc p) n = F.Filtered p n

    lowerInclusion : (p n : ℕ) → AbGroupHom (Lower p n) (F.Filtered p n)
    lowerInclusion zero n = trivGroupHom
    lowerInclusion (suc p) n = F.enlarge p (suc p) ≤-sucℕ n

    module Quotient (p n : ℕ) = QI.ImageQuotient (Lower p n) (F.Filtered p n) (lowerInclusion p n)

    Gr : ℕ → ℕ → AbGroup ℓ-zero
    Gr p n = Quotient.Quotient p n

    lowerDifferential : (p n : ℕ) → AbGroupHom (Lower p n) (Lower p (suc n))
    lowerDifferential zero n = trivGroupHom
    lowerDifferential (suc p) n = F.d p n

    d-square : (p n : ℕ) (x : Lower p n .fst)
      → lowerInclusion p (suc n) .fst (lowerDifferential p n .fst x)
        ≡ F.d p n .fst (lowerInclusion p n .fst x)
    d-square zero n x = sym (IsGroupHom.pres1 (F.d 0 n .snd))
    d-square (suc p) n = F.enlarge-d p (suc p) ≤-sucℕ n

    module Differential (p n : ℕ) = IQM.Construction
      (Lower p n) (F.Filtered p n) (Lower p (suc n)) (F.Filtered p (suc n))
      (lowerInclusion p n) (lowerInclusion p (suc n))
      (lowerDifferential p n) (F.d p n) (d-square p n)

    d : (p n : ℕ) → AbGroupHom (Gr p n) (Gr p (suc n))
    d p n = Differential.hom p n

    d-on-class : (p n : ℕ) (x : F.Filtered p n .fst)
      → d p n .fst (Quotient.class p n x) ≡ Quotient.class p (suc n) (F.d p n .fst x)
    d-on-class p n x = refl

    d-squared : (p n : ℕ) (x : Gr p n .fst)
      → d p (suc n) .fst (d p n .fst x) ≡ AbGroupStr.0g (Gr p (suc (suc n)) .snd)
    d-squared p n = SQ.elimProp (λ _ → Quotient.Qg.is-set p (suc (suc n)) _ _)
      (λ x → cong (Quotient.class p (suc (suc n))) (F.d-squared p n x))

    complex : (p n : ℕ) → HC.ShortComplex ℓ-zero
    complex p n .HC.ShortComplex.Incoming = Gr p n
    complex p n .HC.ShortComplex.Middle = Gr p (suc n)
    complex p n .HC.ShortComplex.Outgoing = Gr p (suc (suc n))
    complex p n .HC.ShortComplex.incoming = d p n
    complex p n .HC.ShortComplex.outgoing = d p (suc n)
    complex p n .HC.ShortComplex.square-zero = d-squared p n

    module Cohomology (p n : ℕ) = HC.Construction (complex p n)

    FirstPagePositive : ℕ → ℕ → AbGroup ℓ-zero
    FirstPagePositive p n = Cohomology.Homology p n
