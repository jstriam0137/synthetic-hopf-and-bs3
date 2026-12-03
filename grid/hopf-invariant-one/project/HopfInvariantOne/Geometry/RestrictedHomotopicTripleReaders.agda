{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RestrictedHomotopicTripleReaders where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.BarWordExtensionRestriction as Restrict
import HopfInvariantOne.Geometry.RestrictedTripleReaderAgreement as Same
import HopfInvariantOne.Geometry.ForwardBarTripleReaderHomotopy as Homotopy
import HopfInvariantOne.Geometry.ForwardBarTripleReader as Read
import HopfInvariantOne.Geometry.ForwardBarHomotopyTranspose as Transpose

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
    module H = Homotopy.At f g j range s k v (≤-trans fits l₀) (≤-trans fits l₁) (≤-trans fits l₂) t i using (module Covered)
    module E = Same.At f g j range s k v w fits l₀ l₁ l₂ t i using (module From)
  module From (a : A₀.Coverage) (b : A₁.Coverage) (c : A₂.Coverage)
    (x : Ext.At.Values range s (4 + k) w l₀ A₀.Q) (y : Ext.At.Values range (suc s) (3 + k) w l₁ A₁.Q)
    (z : Ext.At.Values range (2 + s) (2 + k) w l₂ A₂.Q) where
    private
      module Large = W.From a b c x y z using (First; Second; module Laws)
      module Small = N.From a b c (V₀.restrict x) (V₁.restrict y) (V₂.restrict z) using (First; Second; module Laws)
      module E₁ = E.From a b c x y z using (module With)
      module H₁ = H.Covered a b c using (module Between)
    module Under (a₀ : Ext.At.Values range s (4 + k) v (≤-trans fits l₀) A₀.Q)
      (a₁ : Ext.At.Values range (suc s) (3 + k) v (≤-trans fits l₁) A₁.Q)
      (a₂ : Ext.At.Values range (2 + s) (2 + k) v (≤-trans fits l₂) A₂.Q) where
      private module Other = N.From a b c a₀ a₁ a₂ using (First; Second; module Laws)
      module Maps (p : Small.First) (q : Small.Second) (u : Large.First) (l : Large.Second)
        (p′ : Other.First) (q′ : Other.Second) where
        private
          module K = H₁.Between (V₀.restrict x) a₀ (V₁.restrict y) a₁ (V₂.restrict z) a₂ p q p′ q′ using (module With)
          module L = Large.Laws u l using (read)
          module R = Other.Laws p′ q′ using (read)
        module With (prior : Ext.At.Values range s (3 + k) v (≤-trans fits l₁) A₁.Q)
          (next : Ext.At.Values range (suc s) (2 + k) v (≤-trans fits l₂) A₂.Q) where
          private
            module C = K.With prior next using (equal)
            module T = Transpose.At.From g j range s k v (≤-trans fits l₁) (≤-trans fits l₂) t i b c
              prior next (V₁.restrict y) a₁ using (Law)
          abstract
            agrees : T.Law → L.read ≡ R.read
            agrees law = sym (E₁.With.agrees p q u l) ∙ C.equal law
