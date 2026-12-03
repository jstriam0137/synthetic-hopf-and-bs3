{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinRankBound where

-- The finite filtration of the actual total path join: its first
-- boundary homology bounds the cardinality of the base cohomology.
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-suc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-sucℕ; suc-≤-suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to real; inr to extra)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties
open import Cubical.Data.FinSet.Cardinality using (cardEquiv)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (Ker)
open import Cubical.HITs.Pushout.Base using (inl; inr; push; cofib∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr; coHomRed; coHomRedGr; coHomFun; coHomFun∙; coHomHom∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.CofiberCohomologyExact as H
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as P
open import HopfInvariantOne.Geometry.ColoredJoinCells using (plus)
open import HopfInvariantOne.Geometry.ColoredJoinTotalBoundary using (adjoin-map)
import HopfInvariantOne.Geometry.ColoredJoinFiniteStages as Stages
import HopfInvariantOne.Geometry.ColoredJoinSphereShift as Shift
import HopfInvariantOne.Geometry.FiniteFiltrationCardinality as Bound
import HopfInvariantOne.Algebra.FiniteBoundaryHomology as Hom
open import HopfInvariantOne.Comparison.Homology using (ShortComplex)
import HopfInvariantOne.Geometry.ColoredJoinLayerCohomology as LC

module At (B : Type₀) (b₀ : B) (m n : ℕ) (G : AbGroup ℓ-zero) where
  d = suc n
  module S = Stages.At B b₀ m d G
  module T = S.X
  V = coHomRedGr d G (plus B)
  spaces : ℕ → Pointed₀
  spaces zero = S.X₊ 0
  spaces (suc j) = S.X₊ j
  links : (j : ℕ) → spaces j →∙ spaces (suc j)
  links zero = idfun∙ _
  links (suc j) = S.incl j
  p : (j : ℕ) → S.X₊ j →∙ plus B
  p j = adjoin-map fst
  ρ : (j : ℕ) → AbGroupHom V (coHomRedGr d G (S.X₊ j))
  ρ j = coHomHom∙ d (p j)
  square : (j : ℕ) (v : V .fst) → H.Exact.restriction (links (suc j)) G d .fst (ρ (suc j) .fst v) ≡ ρ j .fst v
  square j v = H.Functor.compose G d (S.incl j) (p (suc j)) v
    ∙ H.Functor.homotopy G d (p (suc j) ∘∙ S.incl j) (p j)
      (λ { (real _) → refl ; (extra tt) → refl }) v
  module F = Bound.At G n spaces links V ρ square

  private
    trivial : ∀ k → isFinSet (coHomRed k G (cofib∙ (idfun (typ (spaces 0)))))
    trivial k = isContr→isFinSet (0ₕ∙ k , ST.elim (λ _ → ST.isSetPathImplicit)
      (λ h → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM k) (funExt λ x → sym (h .snd) ∙ cong (h .fst) (center x)))))
      where
      center : (x : typ (cofib∙ (idfun (typ (spaces 0))))) → inl tt ≡ x
      center (inl tt) = refl
      center (inr x) = push x
      center (push x i) j = push x (i ∧ j)

  module With (params : ∀ s t → s + t ≤ suc d → (u : P.Label m s) → isFinSet (coHom t G (T.Parameters s u)))
    (detect : isEquiv (ρ m .fst)) where
    module A = S.Assumptions params
    base-finite : isFinSet (V .fst)
    base-finite = EquivPresIsFinSet (invEquiv (_ , detect)) (A.finite m d (0 , refl))
    private
      rel : ∀ j k → k ≤ suc d → isFinSet (coHomRed k G (cofib∙ (links j .fst)))
      rel zero k range = trivial k
      rel (suc j) = A.layer-finite j
      abstract
        cards : (j : ℕ) → isFinSet (F.H₁ j .fst)
        cards j = Hom.At.finite (F.S.L.complex j) (rel j n (≤-trans ≤-sucℕ ≤-sucℕ))
          (rel (suc j) d ≤-sucℕ) (rel (suc (suc j)) (suc d) (0 , refl))
      module R = F.Finite base-finite (λ j → A.finite j d (0 , refl)) cards
      end-index : (j k : ℕ) → R.end j k ≡ k + j
      end-index j zero = refl
      end-index j (suc k) = end-index (suc j) k ∙ +-suc k j

    page-row : ℕ → FinSet ℓ-zero
    page-row j = F.H₁ j .fst , cards j

    row-product : ℕ → ℕ → ℕ
    row-product = R.bound

    page-product : ℕ
    page-product = R.bound 0 m

    upper : card (_ , base-finite) ≤ page-product
    upper = R.total m (λ a → S.initial d (ρ 0 .fst a))
      (subst (λ k → isContr (Ker (ρ k))) (sym (end-index 0 m ∙ +-zero m)) (detect .equiv-proof (0ₕ∙ d)))
