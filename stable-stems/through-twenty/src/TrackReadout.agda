{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TrackReadout where

-- Compare the two ways of indexing the suspension of a loop of
-- mappings, without unfolding a large concrete suspension number.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; lCancel; rCancel; assoc; symDistr; cong-∙)
open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; Susp∙; suspFun∙; suspFun)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open ST using (∣_∣₂; ∥_∥₂)

open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import SuspensionComposition using (S; iterate)
import IndexedSuspensions as I
import EvenTrackObservation as Observation

module At (n d : ℕ) where
  module A = Observation.At (const∙ (S n) (S d)) (idfun∙ (S n))
  abstract
    read : (k : ℕ) (x : fst (A.G 0)) →
      I.Classes.pack (suc (k + n)) (k + d) (fst (A.raise k) x)
        ≡ I.Classes.pack (k + suc n) (k + d) (fst (iterate (suc n) d k) x)
    read zero x = refl
    read (suc k) x = cong I.Classes.step (read k x)

    ident : (k : ℕ) (x : fst (A.G k)) → fst (π'∘∙Hom (suc (k + n)) (idfun∙ (S (k + d)))) x ≡ x
    ident k = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂ (∘∙-idʳ u)
