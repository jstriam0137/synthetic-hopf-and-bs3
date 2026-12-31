{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TowerPrecomposition where

-- A map through an intermediate sphere always lifts one more
-- stage than the first factor when the two sphere dimensions differ.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; discreteℕ)
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; IsGroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; 0ₕ∙)
import HopfInvariantOne.Geometry.FiniteEMLifting as Lift
import HopfInvariantOne.Geometry.SphereInitialEMStage as Initial
open import BinaryTowerLES using (V; module Observation)
open import TowerImage using (Zero; module Through)
open import SteenrodChains using (Profile)
open import AdamsStage using (Spots)
open IsGroupHom

module At (i j : ℕ) (μ : S₊∙ (suc j) →∙ S₊∙ (suc i)) where
  pre : {X : Pointed₀} → fst (V i X) → fst (V j X)
  pre = ST.map (_∘∙ μ)

  Kills : {X : Pointed₀} {G : Group₀} → GroupHom (V j X) G → Type
  Kills {X} f = (u : fst (V i X)) → isInKer f (pre {X} u)

  module Layer (P : Profile) (b : ℕ) (X : Pointed₀) (o : Spots P b X) where
    module A = Observation P b X o using (proj; Y; module S; module E)
    open A using (Y; proj; module S; module E)
    private
      commutes : (x : fst (V i Y)) → pre {X} (fst (proj i) x) ≡ fst (proj j) (pre {Y} x)
      commutes = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ST.∣_∣₂ (∘∙-assoc S.projection u μ)

      coordinate : ¬ (suc i ≡ suc j) → (u : S₊∙ (suc i) →∙ X) → (t : E.Idx) →
        ST.∣ o t ∘∙ (u ∘∙ μ) ∣₂ ≡ 0ₕ∙ (suc (E.m t))
      coordinate neq u t with discreteℕ (suc (E.m t)) (suc j)
      ... | no a = Initial.Initial.other-degree j (E.m t) a _
      ... | yes a = cong ST.∣_∣₂ (sym (∘∙-assoc (o t) u μ))
        ∙ cong (fst g) (Initial.Initial.other-degree i (E.m t) (λ q → neq (sym q ∙ a)) ST.∣ o t ∘∙ u ∣₂)
        ∙ pres1 (snd g)
        where g = coHomHom∙ {G = ℤ/2} (suc (E.m t)) μ

    abstract
      extra : ¬ (suc i ≡ suc j) → (x : fst (V i X)) → isInIm (proj j) (pre {X} x)
      extra neq = ST.elim (λ _ → isProp→isSet T.squash₁) λ u →
        T.map (λ z → ST.∣ fst z ∣₂ , cong ST.∣_∣₂ (snd z))
          (Lift.Coordinates.merely-lift {L = E.coordinates} o (u ∘∙ μ) (coordinate neq u))

      last : {G : Group₀} (f : GroupHom (V j X) G) → ¬ (suc i ≡ suc j) →
        Zero (compGroupHom (proj j) f) → Kills {X} f
      last f neq z x = Through.lift-zero (proj j) f z _ (extra neq x)

      previous : {G : Group₀} (f : GroupHom (V j X) G) → isSurjective (proj i) →
        Kills {Y} (compGroupHom (proj j) f) → Kills {X} f
      previous {G} f onto h x = T.rec (GroupStr.is-set (snd G) _ _)
        (λ v → cong (fst f) (cong (pre {X}) (sym (snd v)) ∙ commutes (fst v))
          ∙ h (fst v)) (onto x)
