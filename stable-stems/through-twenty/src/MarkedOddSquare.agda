{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedOddSquare where

-- Odd square vanishing on a system of representatives, combined
-- with the preceding gap, marks a nullhomotopy on every map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import PointwiseAdem using (E)
open import EMTrackTest using (module At)
open import AdamsTerms using (H)
open IsGroupHom
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; Sq⁺∙)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import SuspendedProjectiveClass using (K)

import EMTrackSquares
import EMTrackReindex
open import PointwiseEven using (Odd)

module On (k : ℕ) (X : Pointed₀)
    (section : (x : fst (H X (2 + k))) → Σ[ u ∈ (X →∙ K (2 + k)) ] (∣ u ∣₂ ≡ x)
       × ((i : ℕ) → Odd i → Sq⁺∙ (2 + k) i ∘∙ u ≡ const∙ _ _))
    (gap : (x : fst (H X (suc k))) → x ≡ 0ₕ∙ (suc k)) where
  private module M = EMTrackReindex.On k X using (module A; compare)
  private module N = At.D (suc k) using (class; pointed)
  module Along (i : ℕ) (ψ : AbGroupHom (H X (suc (k + i))) Scalars) (odd : Odd i) where
    private module L = EMTrackSquares.On.Along k i X ψ
    abstract
      null : (f : typ X → E (2 + k)) → L.R.Null (λ x → Sq⁺ (2 + k) i (f x))
      null f = L.R.connect (L.transfer (L.L.silent silent marked))
        (L.R.fixed (λ x j → fst (snd (snd h) i odd j) x))
        where
        h : Σ[ u ∈ (X →∙ K (2 + k)) ] (∣ u ∣₂ ≡ N.class X f)
           × ((j : ℕ) → Odd j → Sq⁺∙ (2 + k) j ∘∙ u ≡ const∙ _ _)
        h = section (N.class X f)
        silent : (x : fst (H X (suc k))) → fst L.pull x ≡ false
        silent x = cong (fst L.pull) (gap x) ∙ pres1 (snd L.pull)
        marked : T.∥ M.A.D.On.Track X f (fst (fst h)) ∥₁
        marked = M.compare f _ (sym (N.pointed X (fst h) ∙ fst (snd h)))

module Post (k i : ℕ) (X : Pointed₀) (ψ : AbGroupHom (H X (suc (k + i))) Scalars)
    (kills : (x : fst (H X (suc k))) → fst ψ (SqRed⁺ (suc k) i x) ≡ false)
    (gap : (x : fst (H X (2 + k))) → x ≡ 0ₕ∙ (2 + k)) where
  private module L = EMTrackSquares.On.Along k i X ψ
  private module M = EMTrackReindex.On k X using (module A; compare)
  private module N = At.D (suc k) using (class; pointed)
  abstract
    null : (f : typ X → E (2 + k)) → L.R.Null (λ x → Sq⁺ (2 + k) i (f x))
    null f = L.zero (L.L.silent kills (M.compare f M.A.origin
      (gap (N.class X f) ∙ sym (N.pointed X (const∙ _ _)))))
