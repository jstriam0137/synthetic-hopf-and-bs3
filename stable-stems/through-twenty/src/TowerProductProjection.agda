{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TowerProductProjection where

-- Precomposing a representative with a sphere map commutes with
-- the projection through any finite number of Adams stages.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import BinaryTowerLES using (V; module Observation)
open import TowerEstimate using (Tower; step; end; last)
open import TowerPrimary using (down)
open ST using (∣_∣₂)

module By (k l : ℕ) (g : S₊∙ (suc l) →∙ S₊∙ (suc k)) where
  pre : (X : Pointed₀) → fst (V k X) → fst (V l X)
  pre X = ST.map (_∘∙ g)

  abstract
    natural : {X : Pointed₀} (t : Tower X) (x : fst (V k (last t))) →
      fst (down t l) (pre (last t) x) ≡ pre X (fst (down t k) x)
    natural end x = refl
    natural {X} (step P b o t) x = cong (fst (B.proj l)) (natural t x) ∙ commute (fst (down t k) x)
      where
      module B = Observation P b X o
      commute : (v : fst (V k B.Y)) → fst (B.proj l) (pre B.Y v) ≡ pre X (fst (B.proj k) v)
      commute = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ∣_∣₂ (sym (∘∙-assoc B.S.projection u g))
