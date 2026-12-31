{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TowerCoordinates where

-- Read a single matching degree in an observation product. The
-- absence and uniqueness checks range over the actual finite profile.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; not; if_then_else_)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _≡ᵇ_; ≡ᵇ→≡; ≡→≡ᵇ; injSuc)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Fin.Properties using (Fin-fst-≡)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; IsGroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
import HopfInvariantOne.Geometry.FiniteEMLifting as Lift
import HopfInvariantOne.Geometry.SphereInitialEMStage as Initial
open import AdamsStage using (Spots)
open import AdamsAugmentation using (module TwoValues)
open import SteenrodChains using (Profile; shift; count; underBound)
open import SteenrodBasisCoverage using (True; entries)
open import BinaryTowerLES using (V; module Observation)
open import TowerImage using (Zero; module Through)
open IsGroupHom

private
  neg : (b : Bool) → True (not b) → True b → Empty.⊥
  neg true ()
  neg false t ()

module At (P : Profile) (b : ℕ) (X : Pointed₀) (o : Spots P b X) where
  module A = Observation P b X o using (Miss; proj; onto; Y; module E)
  open A using (module E)
  misses : ℕ → ℕ → Bool
  misses k i = not ((b + shift P i) ≡ᵇ k)

  NoAxis : ℕ → Type
  NoAxis k = True (underBound (count P) (misses k))

  abstract
    absent : (k : ℕ) → NoAxis k → A.Miss k
    absent k h (i , t) p = neg ((b + shift P i) ≡ᵇ k)
      (entries (count P) (misses k) h i (<ᵗ→< t)) (≡→≡ᵇ (injSuc p))

    all : (k : ℕ) → NoAxis k → isSurjective (A.proj k)
    all k h = A.onto k (absent k h)

  module Axis (j : E.Idx) where
    k = E.m j
    r = π'∘∙Hom k (o j)
    p = A.proj k
    test : ℕ → Bool
    test i = if i ≡ᵇ fst j then true else misses k i
    Unique = True (underBound (count P) test)

    private
      read : (i : E.Idx) → True (test (fst i)) → (i ≡ j) ⊎ (¬ (suc (E.m i) ≡ suc k))
      read i = decide (fst i ≡ᵇ fst j) (λ t → Fin-fst-≡ (≡ᵇ→≡ t))
        where
        decide : (d : Bool) → (True d → i ≡ j) → True (if d then true else misses k (fst i)) →
          (i ≡ j) ⊎ (¬ (suc (E.m i) ≡ suc k))
        decide true e _ = inl (e _)
        decide false e t = inr (λ h → neg (E.m i ≡ᵇ k) t (≡→≡ᵇ (injSuc h)))

      lift-at : Unique → (u : S₊∙ (suc k) →∙ X) → isInKer r ST.∣ u ∣₂ →
        isInIm p ST.∣ u ∣₂
      lift-at unique u e = T.map (λ z → ST.∣ fst z ∣₂ , cong ST.∣_∣₂ (snd z))
        (Lift.Coordinates.merely-lift {L = E.coordinates} o u every)
        where
        Q : E.Idx → Type
        Q i = ST.∣ o i ∘∙ u ∣₂ ≡ 0ₕ∙ (suc (E.m i))
        at-one : (i : E.Idx) → (i ≡ j) ⊎ (¬ (suc (E.m i) ≡ suc k)) → Q i
        at-one i (inl a) = subst Q (sym a) e
        at-one i (inr a) = Initial.Initial.other-degree k (E.m i) a ST.∣ o i ∘∙ u ∣₂
        every : (i : E.Idx) → Q i
        every i = at-one i (read i (entries (count P) test unique (fst i) (<ᵗ→< (snd i))))

    abstract
      kernel : Unique → (x : fst (V k X)) → isInKer r x → isInIm p x
      kernel h = ST.elim (λ _ → isProp→isSet
        (Cubical.Foundations.HLevels.isPropΠ λ _ → T.squash₁)) (lift-at h)

      dichotomy : (v : fst (V k X)) → ¬ isInKer r v →
        (x : fst (V k X)) → isInKer r x ⊎ (fst r x ≡ fst r v)
      dichotomy v nz x = split (TwoValues.cases (suc k) (fst r v)) (TwoValues.cases (suc k) (fst r x))
        where
        a : fst (V k (Cubical.Homotopy.EilenbergMacLane.Base.EM∙ ℤ/2 (suc k)))
        a = TwoValues.S.generator (suc k)
        split : isInKer r v ⊎ (fst r v ≡ a) → isInKer r x ⊎ (fst r x ≡ a) →
          isInKer r x ⊎ (fst r x ≡ fst r v)
        split (inl h) _ = Empty.rec (nz h)
        split (inr h) (inl e) = inl e
        split (inr h) (inr e) = inr (e ∙ sym h)

      descend : {G : Group₀} (f : GroupHom (V k X) G) → Unique →
        Zero (compGroupHom p f) → (v : fst (V k X)) → isInKer f v → ¬ isInKer r v → Zero f
      descend f h z v e nz = Through.Axis.descend-one p f r (kernel h) z v e (dichotomy v nz)
