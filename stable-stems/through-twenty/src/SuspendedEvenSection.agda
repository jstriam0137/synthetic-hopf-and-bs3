{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspendedEvenSection where

-- Desuspend an arbitrary class, use a section equipped with
-- odd-square nullhomotopies, and lift the data back pointwise.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-suspend)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-suspension-standard)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; Sq⁺-cup-suspend)
open import SuspendedProjectiveClass using (K; suspend-null)
open import PointwiseEven using (Odd)
open import AdamsTerms using (H)
import Cubical.Foundations.HLevels
import SuspendedUniversalClass
import EvenProjectiveSection

module Over (B : Pointed₀) (m : ℕ) where
  private module L = SuspendedUniversalClass.From B using (module S; U; descend; rise)
  module A = EvenProjectiveSection.At B
  n = 2 + m
  Mark : (k : ℕ) → fst (H (L.U k) (k + n)) → Type
  Mark k x = Σ[ f ∈ (L.U k →∙ K (k + n)) ] (∣ f ∣₂ ≡ x) ×
    ((i : ℕ) → Odd i → Sq⁺∙ (k + n) i ∘∙ f ≡ const∙ _ _)

  private
    abstract
      reflects : (f : B →∙ K n) (x : fst (H B n)) → ∣ fst f ∣₂ ≡ ST.map fst x → ∣ f ∣₂ ≡ x
      reflects f = ST.elim (λ x → isProp→isSet
        (Cubical.Foundations.HLevels.isPropΠ λ _ → ST.squash₂ _ _))
        (λ g p → T.rec (ST.squash₂ _ _) (λ t → cong ∣_∣₂
          (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} n) t)) (Iso.fun ST.PathIdTrunc₀Iso p))

      down : (x : fst (H B n)) → A.Represents m (ST.map fst x) → Mark 0 x
      down x (f , p , h) = f , reflects f x p , λ i t →
        →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} (n + i)) (funExt λ y → h y i t)

      inverse : (k : ℕ) (u : fst (H (L.U k) (k + n))) →
        fst (L.rise k n) (fst (L.descend k n) u) ≡ u
      inverse zero u = refl
      inverse (suc k) u = cong (fst (L.S.up k n {A = L.U k}))
        (inverse k (fst (L.S.down k n {A = L.U k}) u)) ∙ L.S.up-down k n {A = L.U k} u

      up : (k : ℕ) (x : fst (H B n)) → Mark 0 x → Mark k (fst (L.rise k n) x)
      up zero x h = h
      up (suc k) x h = cup-suspend (k + n) (fst (up k x h)) ,
        (cup-suspension-standard (k + n) ∣ fst (up k x h) ∣₂ ∙ cong (fst (L.S.up k n {A = L.U k})) (fst (snd (up k x h)))) ,
        (λ i t → Sq⁺-cup-suspend (k + n) i (fst (up k x h))
          ∙ suspend-null ((k + n) + i) (snd (snd (up k x h)) i t))

  abstract
    section : (k : ℕ) → ((y : fst (H B n)) → A.Represents m (ST.map fst y)) →
      (x : fst (H (L.U k) (k + n))) → Mark k x
    section k F x = fst h , (fst (snd h) ∙ inverse k x) , snd (snd h)
      where
      y : fst (H B n)
      y = fst (L.descend k n) x
      h : Mark k (fst (L.rise k n) y)
      h = up k y (down y (F y))
