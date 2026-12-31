{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ObservationExact where

-- An empty degree or one spherical observation controls the kernel
-- one degree below it. The two possible values are used constructively.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; IsGroupHom; isInIm; isInKer; isInjective; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
import HopfInvariantOne.Geometry.FiniteEMLifting as Lift
import HopfInvariantOne.Geometry.SphereInitialEMStage as Initial
open import AdamsStage using (Spots)
open import AdamsAugmentation using (module TwoValues)
open import SteenrodChains using (Profile)
open import BinaryTowerLES using (V; module Observation; module Op; module Elementary)
import TowerCoordinates
open import FreeSteenrodLayer using (module Layer)
open IsGroupHom

module At (P : Profile) (b : ℕ) (X : Pointed₀) (o : Spots P b X) where
  module A = Observation P b X o using (Miss; proj; Y; module S)
  module C = TowerCoordinates.At P b X o using (NoAxis; absent; module Axis)
  module F = π'LES A.S.q
  module E = Layer P b using (L; at; Idx; coordinates; m)
  module I = TowerCoordinates.At P b E.L E.at using (module Axis)
  private module D = π'LES (idfun∙ E.L)

  abstract
    null : (i : E.Idx) → o i ∘∙ A.S.projection ≡ const∙ _ _
    null i = →∙Homogeneous≡ (isHomogeneousEM _) (funExt λ y j → snd y j i)

    off : (k : ℕ) → C.NoAxis k → (x : π' (suc k) E.L) → x ≡ 1π' (suc k)
    off k h = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ST.∣_∣₂ (sym (∘∙-idʳ u)) ∙ T.rec (ST.squash₂ _ _) (cong ST.∣_∣₂)
        (Lift.Coordinates.merely-null {L = E.coordinates} E.at u
          (λ i → Initial.Initial.other-degree k (E.m i) (C.absent k h i) ST.∣ E.at i ∘∙ u ∣₂))

    injects : (k : ℕ) → isSurjective (F.A→B (suc k)) → isInjective (A.proj k)
    injects k sur x ker = T.rec (ST.squash₂ _ _) (λ t →
      sym (snd t) ∙ F.Im-A→B⊂Ker-B→fib k (fst t) (sur (fst t)))
        (F.Ker-fib→A⊂Im-B→fib k x ker)

    vacant : (k : ℕ) → C.NoAxis (suc k) → isInjective (A.proj k)
    vacant k h = injects k (λ x → T.∣ 1π' _ , pres1 (snd (F.A→B (suc k))) ∙ sym (off (suc k) h x) ∣₁)

    realizes : (k : ℕ) → isInjective (A.proj k) → isSurjective (F.A→B (suc k))
    realizes k mono x = F.Ker-B→fib⊂Im-A→B k x
      (mono _ (F.Im-B→fib⊂Ker-fib→A k _ T.∣ x , refl ∣₁))

    doubled : (k : ℕ) (x : π' (suc (suc k)) X) →
      isInIm (A.proj (suc k)) (Op.twice (V (suc k) X) x)
    doubled k x = F.Ker-A→B⊂Im-fib→A (suc k) _
      (pres· (snd (F.A→B (suc k))) x x ∙ Elementary.exponent P b k _)

  module Single (j : E.Idx) (h : C.Axis.Unique j) where
    private module J = I.Axis j
    module R = C.Axis j
    k = E.m j

    abstract
      mono : isInjective J.r
      mono x e = ST.elim {B = λ z → z ≡ fst (D.A→B k) z}
        (λ _ → ST.isSetPathImplicit) (λ u → cong ST.∣_∣₂ (sym (∘∙-idʳ u))) x
        ∙ D.Im-fib→A⊂Ker-A→B k x (J.kernel h x e)

      onto : (x : π' (suc k) X) → ¬ isInKer R.r x → isSurjective (F.A→B k)
      onto x live z = split (J.dichotomy (fst (F.A→B k) x) (λ e → live (compare x ∙ e)) z)
        where
        compare : (y : π' (suc k) X) → fst R.r y ≡ fst J.r (fst (F.A→B k) y)
        compare = ST.elim (λ _ → ST.isSetPathImplicit)
          (λ u → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM _) refl))

        split : isInKer J.r z ⊎ (fst J.r z ≡ fst J.r (fst (F.A→B k) x)) → isInIm (F.A→B k) z
        split (inl p) = T.∣ 1π' _ , pres1 (snd (F.A→B k)) ∙ sym (mono z p) ∣₁
        split (inr p) = T.∣ x , sym (isInjective→isMono J.r mono p) ∣₁

      cases : (x y : π' (suc k) E.L) → (x ≡ 1π' _) ⊎ ((y ≡ 1π' _) ⊎ (x ≡ y))
      cases x y = split (TwoValues.cases _ (fst J.r x)) (TwoValues.cases _ (fst J.r y))
        where
        Choice : π' (suc k) E.L → Type
        Choice t = isInKer J.r t ⊎ (fst J.r t ≡ TwoValues.S.generator (suc k))
        split : Choice x → Choice y → (x ≡ 1π' _) ⊎ ((y ≡ 1π' _) ⊎ (x ≡ y))
        split (inl e) _ = inl (mono x e)
        split (inr e) (inl a) = inr (inl (mono y a))
        split (inr e) (inr a) = inr (inr (isInjective→isMono J.r mono (e ∙ sym a)))
