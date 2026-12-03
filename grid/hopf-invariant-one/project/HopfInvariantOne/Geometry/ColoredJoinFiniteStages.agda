{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinFiniteStages where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; splitℕ-≤)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties
open import Cubical.Data.FinSet.Constructors using (isFinSetΠ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHom; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.ColoredJoinCells using (plus; zero-empty)
open import HopfInvariantOne.Geometry.ColoredJoinTotalBoundary using (adjoin-map)
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as P
import HopfInvariantOne.Geometry.ColoredJoinTotalLayers as Layer
import HopfInvariantOne.Geometry.FiniteWedgeCohomology as F
import HopfInvariantOne.Geometry.ColoredJoinLayerCohomology as H
import HopfInvariantOne.Geometry.ColoredJoinNegativeDegrees as N
import HopfInvariantOne.Geometry.FiniteStageInduction as S

module At (B : Type₀) (b₀ : B) (m D : ℕ) (G : AbGroup ℓ-zero) where
  module X (j : ℕ) = Layer.At B b₀ m j using (Total; advance; Layer; Parameters; ps)
  X₊ : ℕ → Pointed₀
  X₊ j = plus (X.Total j j)
  incl : (j : ℕ) → X₊ j →∙ X₊ (suc j)
  incl j = adjoin-map (X.advance j)
  initial : (d : ℕ) (x : coHomRed d G (X₊ 0)) → x ≡ 0ₕ∙ d
  initial d = ST.elim (λ _ → ST.isSetPathImplicit) λ h → cong ST.∣_∣₂
    (ΣPathP (funExt (λ { (inl (b , a)) → Empty.rec (zero-empty (X.ps 0 b) a) ; (inr tt) → h .snd }) ,
       λ i k → h .snd (i ∨ k)))

  module Assumptions (params : ∀ s t → s + t ≤ suc D → (u : P.Label m s) → isFinSet (coHom t G (X.Parameters s u))) where
    layer-finite : ∀ s d → d ≤ suc D → isFinSet (coHomRed d G (X.Layer s))
    layer-finite s d p with splitℕ-≤ s d
    ... | inr neg = isContr→isFinSet (0ₕ∙ d , λ x → sym (N.At.zero-class B b₀ m s d G neg x))
    ... | inl (t , r) = subst (λ e → isFinSet (coHomRed e G (X.Layer s))) eq known
      where
      eq = +-comm s t ∙ r
      known : isFinSet (coHomRed (s + t) G (X.Layer s))
      known = EquivPresIsFinSet (invEquiv (H.At.coordinates B b₀ m s t G .fst))
        (isFinSetΠ (_ , F.finite-labels m s) (λ u → _ , params s t (subst (_≤ suc D) (sym eq) p) u))

    finite : ∀ j d → d ≤ D → isFinSet (coHomRed d G (X₊ j))
    finite = S.At.finite X₊ incl G D (λ d p → isContr→isFinSet (0ₕ∙ d , λ x → sym (initial d x))) layer-finite
