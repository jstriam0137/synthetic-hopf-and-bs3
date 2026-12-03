{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalStageView where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc; +-zero)
open import Cubical.Data.Nat.Order using (_≤_; ¬-<-zero; pred-≤-pred)
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Tower
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Sphere
open import HopfInvariantOne.Continuation.SuppliedStageFiniteness using (remaining)

conservation : (h i : ℕ) → i ≤ h → remaining h i + i ≡ h
conservation zero zero _ = refl
conservation zero (suc i) le = Empty.rec (¬-<-zero le)
conservation (suc h) zero _ = +-zero (suc h)
conservation (suc h) (suc i) le = +-suc (remaining h i) i ∙ cong suc (conservation h i (pred-≤-pred le))

module At (b w : ℕ) (fits : w ≤ b) (t : Sphere.Factor.Continuation b w fits) where

  private
    module S = Tower.Window.At b w fits 5
    module F = Sphere.Factor.On b w fits t
    module W = Stages.Window b w fits

  record View (i : ℕ) : Type₁ where
    field
      layer : W.Layer (remaining 5 i) (F.X i)
    module L = W.Layer layer
    field
      arrow : Path (Σ[ Z ∈ Pointed₀ ] (Z →∙ F.X i))
        (L.S.next , L.S.projection) (F.X (suc i) , F.step i)
      grade : L.a ≡ suc (remaining 6 i + b)

  -- The public six-arrow fan spells the six projections out individually.
  view : (i : ℕ) → i ≤ 5 → View i
  view 0 le = record { layer = S.first ; arrow = refl ; grade = refl }
  view 1 le = record { layer = t .fst ; arrow = refl ; grade = refl }
  view 2 le = record { layer = t .snd .fst ; arrow = refl ; grade = refl }
  view 3 le = record { layer = t .snd .snd .fst ; arrow = refl ; grade = refl }
  view 4 le = record { layer = t .snd .snd .snd .fst ; arrow = refl ; grade = refl }
  view 5 le = record { layer = t .snd .snd .snd .snd .fst ; arrow = refl ; grade = refl }
  view (suc (suc (suc (suc (suc (suc i)))))) le =
    Empty.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred le))))))
