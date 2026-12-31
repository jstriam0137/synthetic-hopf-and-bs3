{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FirstSquareCore where

-- Keep comparison with the coefficient fibre out of conversion
-- in higher pointwise identities.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module CoherentFirstSquare where
  -- Use reduction after the integral Bockstein as the first square.
  -- The two ways of cancelling three consecutive copies are joined
  -- by an actual square. The same holds for two copies on reductions.

  open import Cubical.Foundations.GroupoidLaws

  private module PointedNullInterchange where
    -- If two consecutive pairs of a composite are null, the outer
    -- contraction and the image of the inner contraction agree.
    -- The two pairs are disjoint, and the endpoints are kept explicit.
    open import Cubical.Foundations.Path using (PathP→compPathR)

    module On {A B C : Pointed₀} (a : A →∙ B) (b : B →∙ C)
        (q : b ∘∙ a ≡ const∙ _ _) where
      erase : (x : typ A) → fst b (fst a x) ≡ pt C
      erase x i = fst (q i) x
      abstract
        base : erase (pt A) ≡ snd (b ∘∙ a)
        base = rUnit (erase (pt A)) ∙ cong (erase (pt A) ∙_) (rUnit refl)
          ∙ sym (PathP→compPathR {p = erase (pt A)} {q = refl} {s = refl} (λ i → snd (q i)))

        along : {x : typ A} (p : x ≡ pt A) →
          erase x ≡ cong (fst b) (cong (fst a) p ∙ snd a) ∙ snd b
        along p = PathP→compPathR {p = cong (fst (b ∘∙ a)) p} {q = refl} (λ i → erase (p i))
          ∙ cong (cong (fst (b ∘∙ a)) p ∙_) (sym (rUnit _) ∙ base)
          ∙ assoc _ _ _ ∙ cong (_∙ snd b) (sym (cong-∙ (fst b) (cong (fst a) p) (snd a)))

      module After {D : Pointed₀} (c : C →∙ D) where
        follow : (x : typ A) → fst c (fst b (fst a x)) ≡ pt D
        follow x = cong (fst c) (erase x) ∙ snd c
        abstract
          interchange : {x : typ A} (p : x ≡ pt A) →
            follow x ≡ cong (fst (c ∘∙ b)) (cong (fst a) p ∙ snd a) ∙ snd (c ∘∙ b)
          interchange p = cong (λ z → cong (fst c) z ∙ snd c) (along p)
            ∙ cong (_∙ snd c) (cong-∙ (fst c) _ (snd b))
            ∙ sym (assoc _ _ _)

  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
  open import PointwiseAdem using (E)

  open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
  import SphereReductionDomain
  import PointwiseIntegralFirst
  import PointwiseFibreReduction

  module At (k : ℕ) where
    n = 2 + k
    private
      module A = PointwiseIntegralFirst.Degree k
      module R = SphereReductionDomain.At (suc k) using (K; Z; s)
      module I₀ = SphereReductionDomain.At n using (s)
      module E₀ = PointwiseFibreReduction.At k using (module A)
    Z = R.Z
    red = fst R.s
    beta = fst E₀.A.β
    op = I₀.s ∘∙ E₀.A.β
    first = fst op
    zero-at = snd op
    module I = PointedNullInterchange.On R.s E₀.A.β (PointwiseFibreReduction.At.null k)
    open I.After I₀.s public renaming (follow to integral; interchange to along)
    abstract
      comparison : (p : n + 1 ≡ suc n) (u : R.K n →∙ R.K (suc n)) →
        PathP (λ i → R.K n →∙ R.K (p i)) (Sq⁺∙ n 1) u → op ≡ u
      comparison p u e = A.For.comparison p u e

      reads : (p : n + 1 ≡ suc n)
        (u : R.K n →∙ R.K (suc n))
        (e : PathP (λ i → R.K n →∙ R.K (p i)) (Sq⁺∙ n 1) u) →
        (x : E n) → first x ≡ fst u x
      reads p u e x i = fst (A.For.comparison p u e i) x

  module Pair (k : ℕ) where
    private
      module A = At k
      module B = At (suc k) using (along; first; integral; zero-at)
    twice : (x : E (2 + k)) → B.first (A.first x) ≡ 0ₖ (4 + k)
    twice x = B.integral (A.beta x)
    abstract
      on-integral : (z : typ A.Z) →
        twice (A.red z) ≡ cong B.first (A.integral z) ∙ B.zero-at
      on-integral z = B.along (A.I.erase z)

  module Triple (k : ℕ) where
    private
      module A = At k
      module B = At (suc k)
      module C = At (2 + k) using (first; zero-at)
    abstract
      coherence : (x : E (2 + k)) → Pair.twice (suc k) (A.first x)
        ≡ cong C.first (Pair.twice k x) ∙ C.zero-at
      coherence x = Pair.on-integral (suc k) (A.beta x)

open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import PointwiseAdem using (E)
open import SuspendedProjectiveClass using (K)
private module S = CoherentFirstSquare using (module At; module Pair; module Triple)

Z : ℕ → Pointed₀
Z k = coHomK-ptd (2 + k)
abstract
  red : (k : ℕ) → typ (Z k) → E (2 + k)
  red = S.At.red

  beta : (k : ℕ) → E (2 + k) → typ (Z (suc k))
  beta = S.At.beta

  red-path : (k : ℕ) → red k ≡ S.At.red k
  red-path k = refl

  beta-path : (k : ℕ) → beta k ≡ S.At.beta k
  beta-path k = refl

first : (k : ℕ) → E (2 + k) → E (3 + k)
first k x = red (suc k) (beta k x)
abstract
  zero-at : (k : ℕ) → first k (0ₖ (2 + k)) ≡ 0ₖ (3 + k)
  zero-at = S.At.zero-at

  integral : (k : ℕ) (x : typ (Z k)) → first k (red k x) ≡ 0ₖ (3 + k)
  integral = S.At.integral
  null : (k : ℕ) (x : typ (Z k)) → beta k (red k x) ≡ pt (Z (suc k))
  null = S.At.I.erase

  comparison : (k : ℕ) (p : (2 + k) + 1 ≡ 3 + k)
    (u : K (2 + k) →∙ K (3 + k)) →
    PathP (λ i → K (2 + k) →∙ K (p i)) (Sq⁺∙ (2 + k) 1) u →
    (first k , zero-at k) ≡ u
  comparison = S.At.comparison

  reads : (k : ℕ) (p : (2 + k) + 1 ≡ 3 + k)
    (u : K (2 + k) →∙ K (3 + k)) →
    PathP (λ i → K (2 + k) →∙ K (p i)) (Sq⁺∙ (2 + k) 1) u →
    (x : E (2 + k)) → first k x ≡ fst u x
  reads = S.At.reads

twice : (k : ℕ) (x : E (2 + k)) → first (suc k) (first k x) ≡ 0ₖ (4 + k)
twice k x = integral (suc k) (beta k x)

abstract
  on-integral : (k : ℕ) (z : typ (Z k)) → twice k (red k z)
    ≡ cong (first (suc k)) (integral k z) ∙ zero-at (suc k)
  on-integral = S.Pair.on-integral
  coherence : (k : ℕ) (x : E (2 + k)) → twice (suc k) (first k x)
    ≡ cong (first (2 + k)) (twice k x) ∙ zero-at (2 + k)
  coherence = S.Triple.coherence
