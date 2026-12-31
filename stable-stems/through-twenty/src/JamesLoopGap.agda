{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesLoopGap where

-- Pass a cohomology gap through a looped second James stage.
-- The two inputs are gaps on its bottom sphere and attaching sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _∸_; _·_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (toSusp; toSuspPointed)
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω^→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (loop-fiber-equivalence)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import StemSeven.JamesStage as Stage
import FiberGap
open FiberGap.With ℤ/2

abstract
  loop-connected : (j k : ℕ) (X : Pointed₀) →
    isConnected (j + k) (typ X) → isConnected k (typ ((Ω^ j) X))
  loop-connected zero k X c = c
  loop-connected (suc j) k X c = isConnectedPath k (loop-connected j (suc k) X
    (subst (λ d → isConnected d (typ X)) (sym (Cubical.Data.Nat.+-suc j k)) c)) _ _

  unit : (n k r : ℕ) → r ≤ ((suc n + suc n) ∸ k) →
    isConnectedFun r (fst (Ω^→ k (toSuspPointed (S₊∙ (suc n)))))
  unit n k r h = isConnectedFun≤ r _ _ h
    (isConnectedΩ^→ (n + suc n) k (toSuspPointed (S₊∙ (suc n)))
      (isConnectedσ n {A = S₊∙ (suc n)} (sphereConnected (suc n))))

  shift : (n k b : ℕ) → suc b ≤ ((suc n + suc n) ∸ k) →
    Gap b (typ ((Ω^ k) (S₊∙ (suc n)))) → Gap b (typ ((Ω^ k) (Ω (S₊∙ (2 + n)))))
  shift n k b h = by-map b _ (unit n k (suc b) h)

module With (a k : ℕ) where
  private module A = Stage.At a
  open A using (s; t; d; X; Y; read; bottom; rim)

  private
    abstract
      bottom-connected : isConnectedFun (suc s) (fst bottom)
      bottom-connected = inrConnected (suc s) (λ _ → tt) (fold⋁ ∘ A.J₂.W)
        (isConnected→isConnectedFun (suc s) (isConnectedRetractFromIso (suc s)
          (IsoSphereJoin (suc a) (suc a)) (sphereConnected s)))

  module At (b r j : ℕ) (size : 2 + b ≡ j + r) (under : j ≤ r)
    (base : k + suc j ≤ suc d)
    (low : r ≤ (suc s ∸ k)) (mid : suc b ≤ (t ∸ k)) (high : 2 + b ≤ ((3 · d) ∸ k)) where
    private
      f = Ω^→ k bottom
      e = loop-fiber-equivalence k bottom
      abstract
        c : isConnectedFun r (fst f)
        c = isConnectedFun≤ _ _ _ low (isConnectedΩ^→ s k bottom bottom-connected)
        conn : isConnected (suc j) (typ ((Ω^ k) A.stage))
        conn = isConnectedFun→isConnected (suc j) (isConnectedFunCancel (fst f) (λ _ → tt) j
          (isConnectedFun≤ j r _ under c)
          (isConnected→isConnectedFun (suc j) (loop-connected k (suc j) X
            (isConnectedSubtr (k + suc j) (fst base)
              (subst (λ m → isConnected m (typ X)) (sym (snd base)) (sphereConnected d))))))

    abstract
      step : Gap b (typ ((Ω^ k) (S₊∙ s))) → Gap (suc b) (typ ((Ω^ k) X)) →
        Gap (suc b) (typ ((Ω^ k) (Ω Y)))
      step small previous = by-map (suc b) (fst (Ω^→ k read))
        (isConnectedFun≤ _ _ _ high (isConnectedΩ^→ _ k read A.read-connected))
        (Step.ascend f b j r size conn c
          (by-map b (fst (fst e)) (isEquiv→isConnected _ (snd (fst e)) (suc b))
            (by-map b (fst (Ω^→ k rim))
              (isConnectedFun≤ _ _ _ mid (isConnectedΩ^→ _ k rim A.rim-connected)) small))
          previous)
