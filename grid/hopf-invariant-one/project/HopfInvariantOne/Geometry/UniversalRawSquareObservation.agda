{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.UniversalRawSquareObservation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; module PlusBis)
open import Cubical.Data.Nat.Order using (_<_; _≤_; splitℕ-<; <-asym)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.List as L
import Cubical.Data.Vec as V
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ)
import HopfInvariantOne.SteenrodSource.CohomologyCartan as Cartan
open import HopfInvariantOne.SteenrodSource.SqExtended using (square-output-degree)
import HopfInvariantOne.Geometry.UniversalProjectiveWordReadback as U
import HopfInvariantOne.Geometry.ProjectiveExternalCartanConvolution as Sq
import HopfInvariantOne.Geometry.TaggedExternalRead as R
import HopfInvariantOne.Algebra.ProjectiveCartanFunctionals as F

snoc : ∀ {p} → V.Vec ℕ p → ℕ → V.Vec ℕ (suc p)
snoc V.[] a = a V.∷ V.[]
snoc (b V.∷ ds) a = b V.∷ snoc ds a
chron : (w : L.List ℕ) → V.Vec ℕ (L.length w)
chron L.[] = V.[]
chron (a L.∷ w) = snoc (chron w) a
word : ∀ {p} X → V.Vec ℕ p → R.Class X → R.Class X
word X V.[] c = c
word X (a V.∷ w) c = word X w (Sq.sq X a c)
private
  snoc-word : ∀ {p} X (w : V.Vec ℕ p) a c → word X (snoc w a) c ≡ Sq.sq X a (word X w c)
  snoc-word X V.[] a c = refl
  snoc-word X (b V.∷ ds) a c = snoc-word X ds a (Sq.sq X b c)
module At (X : Type₀) where
  module O = U.At X using (module C; module Q; module Test)
  module C = Cartan.Construction X using (SqH⁺; SqH⁺-above; SqH⁺-bounded)
  private
    one : ∀ (ρ : R.Read X) a c → R.read X ρ (O.C.apply-square a c) ≡ R.read X ρ (Sq.sq X a c)
    one ρ a (d , x) = cases (splitℕ-< d a)
      where
      cases : (d < a) ⊎ (a ≤ d) → R.read X ρ (O.C.apply-square a (d , x)) ≡ R.read X ρ (Sq.sq X a (d , x))
      cases (inr fits) = cong (ρ _ .fst) (O.C.T.unstable-below d a fits x) ∙ sym (O.Q.cast ρ (square-output-degree d a) _)
        ∙ cong (ρ _ .fst) (sym (C.SqH⁺-bounded d a fits x))
      cases (inl above) = cong (ρ _ .fst) (O.C.T.unstable-above d a (<-asym above) x) ∙ IsGroupHom.pres1 (ρ _ .snd)
        ∙ sym (cong (ρ _ .fst) (C.SqH⁺-above d a above x) ∙ IsGroupHom.pres1 (ρ _ .snd))

  native : ∀ ρ w c → R.read X ρ (O.C.homogeneous-word w c) ≡ R.read X ρ (word X (chron w) c)
  native ρ L.[] c = refl
  native ρ (a L.∷ w) c = one ρ a (O.C.homogeneous-word w c)
    ∙ native (O.Q.square ρ a) w c ∙ cong (R.read X ρ) (sym (snoc-word X (chron w) a c))

  module Universal (n : ℕ) where
    module T = O.Test n using (coordinates; graded; on-generator; module U)
    observes : ∀ (x : coHom n ℤ/2 X) ρ w →
      R.read T.U.Space (T.coordinates x ρ) (T.U.generator w) ≡ R.read X ρ (word X (chron w) (n , x))
    observes x ρ w = cong (R.read X ρ) (T.on-generator x w) ∙ native ρ w (n , x)
