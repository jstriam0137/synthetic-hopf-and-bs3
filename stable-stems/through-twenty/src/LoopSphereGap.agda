{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LoopSphereGap where

-- For K ≤ n − 2 the K-fold loop space of S^(n+K) has zero
-- mod-two cohomology in degree 2n+K. At the kth James step
-- the bottom of the looped fibre lies in degree 2n+k−1.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _∸_; ∸+)
open import Cubical.Data.Nat.Order using (_≤_; <→≢; ≤-refl; ≤-trans; ≤-sucℕ)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω^_; flipΩPath)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import FiberGap
open FiberGap.With ℤ/2 using (Gap; raw)
open import JamesLoopGap using (module With; shift)

abstract
  below : {k r d : ℕ} → k + r ≤ d → r ≤ (d ∸ k)
  below {k} {r} (m , p) = m , sym (∸+ (m + r) k) ∙ cong (_∸ k) (solveℕ! ∙ p)

private
  abstract
    raise-gap : (k v b : ℕ) → suc b ≤ (suc v + suc v) → Gap b (typ (S₊∙ (suc v))) →
      Gap b (typ ((Ω^ k) (S₊∙ (suc (k + v)))))
    raise-gap zero v b bound gap = gap
    raise-gap (suc k) v b (m , p) gap = subst (λ X → Gap b (typ X))
      (sym (flipΩPath {A = S₊∙ (2 + (k + v))} k)) (shift (k + v) k b
      (below {k} {suc b} ((k + m) , solveℕ! ∙ cong ((k + k) +_) p ∙ solveℕ!))
      (raise-gap k v b (m , p) gap))

module At (K a : ℕ) where
  t = K + a
  n = 2 + t
  v = λ (k : ℕ) → 2 + (k + (t + t))
  b = suc (v K)
  z = suc b
  d = 2 + (K + t)

  private
    off = Sphere.Initial.other-degree
    module Step (k m : ℕ) (under : m + suc k ≡ K) where
      module J = With.At (k + t) k b (n + n) (suc K) solveℕ!
        ((3 + (a + a + K)) , solveℕ!) ((1 + a) , solveℕ!)
        (below {k} {n + n} (k , solveℕ!))
        (below {k} {z} ((a + (k + k)) , solveℕ!))
        (below {k} {suc z} ((1 + (a + (k + k))) , solveℕ!))

      abstract
        small : Gap b (typ ((Ω^ k) (S₊∙ (suc (suc (k + t) + suc (k + t))))))
        small = subst {x = k + v k} (λ j → Gap b (typ ((Ω^ k) (S₊∙ (suc j)))))
          solveℕ! (raise-gap k (v k) b
            ((2 + (a + a + K + k + k)) , solveℕ!)
            (raw (S₊∙ (suc (v k))) (off (v k) (v K) λ p →
              <→≢ {n = suc (v k)} {m = b}
                (m , solveℕ! ∙ cong (λ i → suc (v i)) under) (sym p))))

  abstract
    loop : (k : ℕ) → k ≤ K → Gap z (typ ((Ω^ k) (S₊∙ (2 + (k + t)))))
    loop zero _ = raw (S₊∙ n) (off (suc t) b λ p →
      <→≢ {n = n} {m = z} ((1 + (t + K)) , solveℕ!) (sym p))
    loop (suc k) (m , p) = subst (λ X → Gap z (typ X))
      (sym (flipΩPath {A = S₊∙ (2 + (suc k + t))} k)) (Step.J.step k m p (Step.small k m p)
      (loop k (≤-trans ≤-sucℕ (m , p))))

  abstract
    gap : Gap z (typ ((Ω^ K) (S₊∙ d)))
    gap = loop K ≤-refl
