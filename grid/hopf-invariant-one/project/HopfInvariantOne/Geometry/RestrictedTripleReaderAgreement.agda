{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RestrictedTripleReaderAgreement where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
import HopfInvariantOne.Algebra.FreeLeadingFormCoefficientChange as Numeric
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.BarWordExtensionRestriction as Restrict
import HopfInvariantOne.Geometry.RestrictedForwardBarForms as Forms
import HopfInvariantOne.Geometry.ForwardBarTripleReader as Read
import HopfInvariantOne.Geometry.ForwardMilnorMiddleAgreement as Align

module At {X : Pointed₀} {A B C : EMCoordinates}
  (f : Observations X A) (g : Observations (Stage.next f) B) (j : Observations (Stage.next g) C)
  (range : G.Cutoffs) (s k v w : ℕ) (fits : v ≤ w)
  (l₀ : w ≤ 4 + k) (l₁ : w ≤ 3 + k) (l₂ : w ≤ 2 + k) (t : ℕ) (i : t ≤ v) where
  private
    n = k + t
    module A₀ = Full.Layer f (2 + n) using (Q; Coverage)
    module A₁ = Full.Layer g (suc n) using (Q; Coverage)
    module A₂ = Full.Layer j n using (Q; Coverage)
    module V₀ = Restrict.At range s (4 + k) v w fits (≤-trans fits l₀) l₀ A₀.Q using (restrict)
    module V₁ = Restrict.At range (suc s) (3 + k) v w fits (≤-trans fits l₁) l₁ A₁.Q using (restrict)
    module V₂ = Restrict.At range (2 + s) (2 + k) v w fits (≤-trans fits l₂) l₂ A₂.Q using (restrict)
    module W = Read.At f g j range s k w l₀ l₁ l₂ t (≤-trans i fits) using (module From)
    module N = Read.At f g j range s k v (≤-trans fits l₀) (≤-trans fits l₁) (≤-trans fits l₂) t i using (module From)
    module P = Bar.In range t using (B)
  module From (a : A₀.Coverage) (b : A₁.Coverage) (c : A₂.Coverage)
    (x : Ext.At.Values range s (4 + k) w l₀ A₀.Q) (y : Ext.At.Values range (suc s) (3 + k) w l₁ A₁.Q)
    (z : Ext.At.Values range (2 + s) (2 + k) w l₂ A₂.Q) where
    private
      module Large = W.From a b c x y z using (First; Second; module Laws)
      module Small = N.From a b c (V₀.restrict x) (V₁.restrict y) (V₂.restrict z) using (First; Second; module Laws)
    module With (p : Small.First) (q : Small.Second) (u : Large.First) (l : Large.Second) where
      private
        module S = Small.Laws p q using (chain; read; read-computes)
        module W′ = Large.Laws u l using (chain; read; read-computes)
        numeric = GroupEquiv→GroupHom (Numeric.At.numeric (P.B (suc s)) (P.B (2 + s)))
      abstract
        agrees : S.read ≡ W′.read
        agrees = S.read-computes ∙ Align.At.From.agrees range t s _ _ _ S.chain W′.chain
          (cong (λ h → compGroupHom h numeric) (Forms.At.pull range (suc s) (3 + k) v w fits (≤-trans fits l₁) l₁ A₁.Q y t i))
          ∙ sym W′.read-computes
