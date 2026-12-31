{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MarkedEighthTrack where

-- The octonionic letter marks the rank-one restriction in degree 51.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Foundations.Isomorphism using (Iso)

private module MarkedEighthLetter where
  -- Detect the first Adams observation of the octonionic class.

  open import Cubical.Data.Nat.Order using (<→≢)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; coHomRed)
  open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)
  open import HopfInvariantOne.Geometry.SphereInitialEMStage using (module Initial)
  open import MarkedNuTrack using (L; degree)
  open import MarkedSecondLayer using (K)
  open import MarkedFirstLetter using (module One)
  open ST using (∣_∣₂)

  S = S₊∙ 53

  column : (i : Fin 6) → (S →∙ L) → S →∙ K (suc (degree i))
  column i u = (λ x → fst u x i) , λ j → snd u j i

  Hit : (S →∙ L) → Type
  Hit u = ¬ (∣ column (3 , tt) u ∣₂ ≡ 0ₕ∙ 53)

  abstract
    same : (f g : S →∙ L) → Hit f → Hit g → T.∥ f ≡ g ∥₁
    same f g hf hg = T.map assemble (finite-choice (λ i → column i f ≡ column i g) choose)
      where
      other : (i : Fin 6) → ¬ (degree i ≡ 52) → T.∥ column i f ≡ column i g ∥₁
      other i p = Iso.fun ST.PathIdTrunc₀Iso
        (zero ∣ column i f ∣₂ ∙ sym (zero ∣ column i g ∣₂))
        where
        zero : (x : coHomRed (suc (degree i)) ℤ/2 S) → x ≡ 0ₕ∙ _
        zero = Initial.other-degree 52 (degree i) (λ q → p (Cubical.Data.Nat.injSuc q))
      choose : (i : Fin 6) → T.∥ column i f ≡ column i g ∥₁
      choose (0 , tt) = other (0 , tt) (<→≢ (6 , refl))
      choose (1 , tt) = other (1 , tt) (<→≢ (5 , refl))
      choose (2 , tt) = other (2 , tt) (<→≢ (3 , refl))
      choose (3 , tt) = Iso.fun ST.PathIdTrunc₀Iso (One.detects 51 ∣ column (3 , tt) f ∣₂ ∣ column (3 , tt) g ∣₂ hf hg)
      choose (4 , tt) = other (4 , tt) (λ q → <→≢ (7 , refl) (sym q))
      choose (5 , tt) = other (5 , tt) (λ q → <→≢ (23 , refl) (sym q))
      assemble : ((i : Fin 6) → column i f ≡ column i g) → f ≡ g
      fst (assemble e j) x i = fst (e i j) x
      snd (assemble e j) l i = snd (e i j) l

open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; coHomFun∙)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-suspend)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-suspension-standard)
open import HopfInvariantOne.Geometry.CofiberCohomologyConnecting using (module Suspension)
open import MarkedAdjointBoundary using (suspend)
open import MarkedSecondLayer using (K)
open import MarkedHighNull using (B)
open import MarkedNuTrack using (degree)
open import MarkedDoubleLoopFamily using (v; χ; module Axis)
import MarkedHighNull
import MarkedAdjointBoundary as Boundary
import FiniteLayerTrack
import Cubical.Homotopy.Loopspace
import Cubical.Data.Nat.Order
import HopfInvariantOne.Geometry.InitialCoordinateParity as Read
import SphereReductionDomain
import MarkedNuTrack

import DoubleLoopComparison as Double
open ST using (∣_∣₂)

module I = SphereReductionDomain.At 50
i : S₊∙ 51 →∙ B
i = (λ x → pt MarkedHighNull.Z , fst I.s (fst I.i x)) , snd′
  where
  snd′ : (pt MarkedHighNull.Z , fst I.s (fst I.i (pt (S₊∙ 51)))) ≡ pt B
  snd′ j = pt MarkedHighNull.Z , snd I.s j

private
  module S = Suspension ℤ/2
  abstract
    next : {A D : Pointed₀} (d : ℕ) (u : D →∙ K d) (a : A →∙ D) →
      ¬ (∣ u ∘∙ a ∣₂ ≡ 0ₕ∙ d) → ¬ (∣ cup-suspend d u ∘∙ suspend a ∣₂ ≡ 0ₕ∙ (suc d))
    next {A} d u a live p = live (S.up-injective d {A = A}
      (sym (S.up-natural d a ∣ u ∣₂)
        ∙ cong (coHomFun∙ (suc d) (suspend a)) (sym (cup-suspension-standard d ∣ u ∣₂))
        ∙ p ∙ sym (IsGroupHom.pres1 (snd (S.up d {A = A})))))

    bottom : ¬ (∣ χ 3 ∘∙ i ∣₂ ≡ 0ₕ∙ 51)
    bottom p = Read.Sphere.fundamental-nonzero 49 (sym I.reads
      ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 51) refl) ∙ p)

abstract
  marked : MarkedEighthLetter.Hit (v ∘∙ suspend (suspend i))
  marked p = next 52 (Axis.u 3) (suspend i) (next 51 (χ 3) i bottom)
    (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 53) refl) ∙ p)

  skip : (i : Fin 6) → ¬ (degree i ≡ 53)
  skip (0 , tt) = λ q → Cubical.Data.Nat.Order.<→≢ (7 , refl) q
  skip (1 , tt) = λ q → Cubical.Data.Nat.Order.<→≢ (6 , refl) q
  skip (2 , tt) = λ q → Cubical.Data.Nat.Order.<→≢ (4 , refl) q
  skip (3 , tt) = λ q → Cubical.Data.Nat.Order.<→≢ (0 , refl) q
  skip (4 , tt) = λ q → Cubical.Data.Nat.Order.<→≢ (6 , refl) (sym q)
  skip (5 , tt) = λ q → Cubical.Data.Nat.Order.<→≢ (22 , refl) (sym q)

private module Track = FiniteLayerTrack.At degree 52 skip using (unique)

module Along {X : Pointed₀} (q : X →∙ Double.L) where
  adj : B →∙ Cubical.Homotopy.Loopspace.Ω (fiber∙ q)
  adj = Boundary.adj (Boundary.boundary q ∘∙ Boundary.adj v)
  Test : (S₊∙ 53 →∙ X) → Type
  Test a = v ∘∙ suspend (suspend i) ≡ q ∘∙ a

  abstract
    exists : (a : S₊∙ 53 →∙ X) → MarkedEighthLetter.Hit (q ∘∙ a) → T.∥ Test a ∥₁
    exists a = MarkedEighthLetter.same (v ∘∙ suspend (suspend i)) (q ∘∙ a) marked

  module At (a : S₊∙ 53 →∙ X) (p : Test a) where
    open Boundary.On i q v a p public using (null)

  Matching = Σ[ ν ∈ (S₊∙ 53 →∙ X) ] Test ν

  abstract
    same : (r s : Matching) → ∣ fst r ∣₂ ≡ ∣ fst s ∣₂ → T.∥ r ≡ s ∥₁
    same (a , e) (b , f) u = T.rec T.squash₁ (λ v → compare b v f) (Iso.fun ST.PathIdTrunc₀Iso u)
      where
      compare : (c : S₊∙ 53 →∙ X) → a ≡ c → (h : Test c) → T.∥ Path Matching (a , e) (c , h) ∥₁
      compare c t = J (λ d r → (h : Test d) → T.∥ Path Matching (a , e) (d , h) ∥₁)
        (λ h → T.map (cong (a ,_)) (Track.unique _ _ e h)) t

    independent : (a b : S₊∙ 53 →∙ X) (e : Test a) (f : Test b) →
      ∣ a ∣₂ ≡ ∣ b ∣₂ → ∣ At.null a e ∣₂ ≡ ∣ At.null b f ∣₂
    independent a b e f u = T.rec (ST.squash₂ _ _)
      (cong (λ r → ∣ At.null (fst r) (snd r) ∣₂)) (same (a , e) (b , f) u)
