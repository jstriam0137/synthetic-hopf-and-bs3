{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RightSuspension where

-- Naturality under precomposition, with a suspended right factor.
-- The output is a homomorphism even on unstable groups.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SuspensionComposition using (S; raise)
open import SpectrumDescent using (outer)
import StemSeven.EtaPre as Pre

module Along (m n d : ℕ) (g : S n →∙ S m) where
  by = Pre.With.At.by g (S d)
  after : (k : ℕ) → GroupHom (π'Gr (suc (k + m)) (S (k + d))) (π'Gr (suc (k + n)) (S (k + d)))
  after k = Pre.With.At.by (raise n m k g) (S (k + d))

  private
    abstract
      step : (k : ℕ) (x : π' (suc (suc (k + m))) (S (k + d))) →
        fst (suspMapπ'Hom (suc (k + n))) (fst (after k) x) ≡
          fst (after (suc k)) (fst (suspMapπ'Hom (suc (k + m))) x)
      step k = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ST.∣_∣₂ (suspend-composite-at (suc (k + m)) (suc (k + n)) f
          (suspMap (k + n) (raise n m k g)))

  abstract
    natural : (k : ℕ) (x : π' (suc (suc m)) (S d)) →
      fst (outer n d k) (fst by x) ≡ fst (after k) (fst (outer m d k) x)
    natural zero x = refl
    natural (suc k) x = cong (fst (suspMapπ'Hom (suc (k + n)))) (natural k x)
      ∙ step k (fst (outer m d k) x)
