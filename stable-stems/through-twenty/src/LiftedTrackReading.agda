{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module LiftedTrackReading where

-- For a normalized lift, a change of a track contributes the
-- pullback of a single cohomology class on its parameter space.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)

private module LiftedTrackAction where
  -- Lift a change of tracks through a second homotopy fibre while
  -- fixing the zero section of the action. The correction at the
  -- wedge point only concerns the right axis.
  open import Cubical.Foundations.HLevels
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Nat.Order using (_≤_)
  open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_; ⋁↪)
  open import Cubical.HITs.Pushout.Base using (inl; inr; push)
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedFun≤; module elim)
  open import Cubical.Homotopy.BlakersMassey using (isConnected⋁↪)

  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Foundations.GroupoidLaws using (assoc; lUnit; rCancel)
  open import Cubical.Data.Sigma using (ΣPathP)

  module On {Y K Z : Pointed₀} (q : Y →∙ K)
      (τ : typ Y → typ Z → typ Y)
      (id₀ : (y : typ Y) → τ y (pt Z) ≡ y)
      (n m d : ℕ) (c : isConnected (2 + n) (typ (fiber∙ q))) (cz : isConnected (2 + m) (typ Z))
      (level : isOfHLevel (suc d) (typ K)) (bound : d ≤ suc m + suc n)
      (null : (z : typ Z) → fst q (τ (pt Y) z) ≡ pt K) where
    F = fiber∙ q
    R = Product∙ F Z
    base : R →∙ Y
    base = (λ s → τ (fst (fst s)) (snd s)) , id₀ (pt Y)

    private
      W = F ⋁∙ₗ Z
      i : typ W → typ R
      i = ⋁↪ {A = F} {B = Z}
      L : typ Y → Type
      L y = fst q y ≡ pt K
      T : typ R → TypeOfHLevel ℓ-zero d
      T s = L (fst base s) , isOfHLevelPath' d level _ _
      start : (u : typ F) → L (fst base (u , pt Z))
      start u = subst L (sym (id₀ (fst u))) (snd u)
      first₀ : (u : typ F) → PathP (λ i → L (id₀ (fst u) i)) (start u) (snd u)
      first₀ u = symP (subst-filler L (sym (id₀ (fst u))) (snd u))

      join : {X : Type} {x y : X} (p r : x ≡ y) → p ∙ (sym p ∙ r) ≡ r
      join p r = assoc p (sym p) r ∙ cong (_∙ r) (rCancel p) ∙ sym (lUnit r)
      side : (z : typ Z) → L (fst base (pt F , z))
      side z = null z ∙ (sym (null (pt Z)) ∙ start (pt F))

      section : (w : typ W) → fst (T (i w))
      section (inl u) = start u
      section (inr z) = side z
      section (push tt j) = join (null (pt Z)) (start (pt F)) (~ j)
      iso = elim.isIsoPrecompose i d T (isConnectedFun≤ d (suc m + suc n) i bound (isConnected⋁↪ c cz))

    abstract
      extended : (s : typ R) → L (fst base s)
      extended = Iso.inv iso section
      left : (y : typ F) → extended (y , pt Z) ≡ start y
      left y = funExt⁻ (Iso.sec iso section) (inl y)

    act : typ R → typ F
    act s = fst base s , extended s
    unit : (y : typ F) → act (y , pt Z) ≡ y
    unit y = ΣPathP (id₀ (fst y) , left y ◁ first₀ y)
    action : R →∙ F
    action = act , unit (pt F)
    fixed : (i : I) → fst (snd action i) ≡ id₀ (pt Y) i
    fixed i = refl

open import Cubical.Data.Bool using (false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import AdamsTerms using (H; module At)
open IsGroupHom

open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.HLevels
open import Cubical.Homotopy.Connected using (isConnected)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (left-inclusion; right-inclusion)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
import DiagonalRestriction

module Along {Y M Z : Pointed₀} (q : Y →∙ M)
    (τ : typ Y → typ Z → typ Y)
    (id₀ : (y : typ Y) → τ y (pt Z) ≡ y)
    (c : isConnected 42 (typ (fiber∙ q))) (cz : isConnected 60 (typ Z))
    (level : isOfHLevel 65 (typ M))
    (null : (z : typ Z) → fst q (τ (pt Y) z) ≡ pt M) where
  module A = LiftedTrackAction.On q τ id₀ 40 58 64 c cz level (36 , refl) null
  open A public using (F; action)
  p : F →∙ Y
  p = fst , refl
  axis : Z →∙ F
  axis = action ∘∙ right-inclusion F Z

  module At-map {X : Pointed₀} (cx : isConnected 42 (typ X))
      (g : X →∙ F) (z : X →∙ Z) where
    private
      P = Product∙ X X
      pair : P →∙ Product∙ F Z
      pair = (λ s → fst g (fst s) , fst z (snd s)) , λ i → snd g i , snd z i
      w = action ∘∙ pair
      diag : X →∙ P
      diag = (λ x → x , x) , refl
      i = left-inclusion X X
      k = right-inclusion X X

    shifted : X →∙ F
    shifted = w ∘∙ diag

    abstract
      formula : (a : fst (H F 63)) →
        coHomFun∙ 63 shifted a ≡ AbGroupStr._+_ (snd (H X 63))
          (coHomFun∙ 63 g a) (coHomFun∙ 63 z (coHomFun∙ 63 axis a))
      formula a = sym (Functor.compose ℤ/2 63 diag w a)
        ∙ DiagonalRestriction.At.With.formula X 40 cx 63 (17 , refl) (coHomFun∙ 63 w a)
        ∙ cong₂ (AbGroupStr._+_ (snd (H X 63)))
          (Functor.compose ℤ/2 63 i w a ∙ Functor.homotopy ℤ/2 63 (w ∘∙ i) g
            (λ x → cong (λ y → fst action (fst g x , y)) (snd z) ∙ A.unit (fst g x)) a)
          (Functor.compose ℤ/2 63 k w a ∙ Functor.homotopy ℤ/2 63 (w ∘∙ k) (axis ∘∙ z)
            (λ x → cong (λ y → fst action (y , fst z x)) (snd g)) a
            ∙ sym (Functor.compose ℤ/2 63 z axis a))

      stable : (χ : AbGroupHom (H X 63) Scalars) (a : fst (H F 63)) →
        fst χ (coHomFun∙ 63 z (coHomFun∙ 63 axis a)) ≡ false →
        fst χ (coHomFun∙ 63 shifted a) ≡ fst χ (coHomFun∙ 63 g a)
      stable χ a t = cong (fst χ) (formula a) ∙ pres· (snd χ) _ _
        ∙ cong (AbGroupStr._+_ (snd Scalars) (fst χ (coHomFun∙ 63 g a))) t
        ∙ AbGroupStr.+IdR (snd Scalars) _
