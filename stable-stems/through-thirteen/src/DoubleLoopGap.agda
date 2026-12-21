{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DoubleLoopGap where

-- For every 24-cell attached to S¹², H²³ of the double loop
-- space vanishes. Peel off the two looped James stages and the
-- actual attachment. Their looped fibres start in degrees 19,20,21.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (<→≢; _≤_; ≤-trans)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.HITs.Pushout.Base using (inr; push)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (Susp∙; toSusp; toSuspPointed)
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (loop-fiber-equivalence)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (cup-suspension-red-equivalence)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (suspension-zero)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import StemSeven.JamesStage as Stage
import FiberGap
open FiberGap.With ℤ/2

suspend : (n : ℕ) (X : Pointed₀) → Reduced n X → Reduced (suc n) (Susp∙ (typ X))
suspend n X g y = sym (secEq e y) ∙ cong (fst e) (g (invEq e y)) ∙ suspension-zero X n
  where e = cup-suspension-red-equivalence {A = X} n

private
  module A = Stage.At 8
  module B = Stage.At 9
  off = Sphere.Initial.other-degree
  base : {U V : Pointed₀} (f : U →∙ V) → isConnected 6 (typ U) →
    isConnectedFun 19 (fst f) → isConnected 6 (typ V)
  base f a c = isConnectedFun→isConnected 6 (isConnectedFunCancel (fst f) (λ _ → tt) 5
    (isConnectedFun≤ 5 19 _ (14 , refl) c) (isConnected→isConnectedFun 6 a))

-- The same argument applies to two successive gaps.
module Range (d k : ℕ) (size : 2 + suc d ≡ k + 19) (height : suc k ≤ 6)
  (low : 2 + d ≤ 23) (high : 3 + d ≤ 24)
  (off₁₉ : ¬ (suc d ≡ 19)) (off₂₀ : ¬ (suc d ≡ 20)) (off₁₀ : ¬ (2 + d ≡ 10)) where
  step : {U V : Pointed₀} (f : U →∙ V) → isConnected 6 (typ U) →
    isConnectedFun 19 (fst f) → Gap (suc d) (typ (fiber∙ f)) → Gap (2 + d) (typ U) → Gap (2 + d) (typ V)
  step {V = V} f a c = Step.ascend f (suc d) k 19 size (isConnectedSubtr (suc k) (fst height) (subst (λ n → isConnected n (typ V)) (sym (snd height)) (base f a c))) c

  -- A highly connected map of the bottom sphere into the fibre
  -- suffices. We never need a model for the entire loop space.
  abstract
    first : Gap (2 + d) (typ (Ω (S₊∙ 11)))
    first = by-map (2 + d) (fst A.read) (isConnectedFun≤ (3 + d) 30 _ (≤-trans high (6 , refl)) A.read-connected)
      (step A.bottom (isConnectedSubtr 6 5 (sphereConnected 10))
        (isConnectedFun≤ 19 20 _ (1 , refl) (inrConnected 20 (λ _ → tt) (fold⋁ ∘ A.J₂.W)
          (isConnected→isConnectedFun 20 (isConnectedRetractFromIso 20
            (IsoSphereJoin 9 9) (sphereConnected 19)))))
        (by-map (suc d) (fst A.rim) (isConnectedFun≤ (2 + d) 28 _ (≤-trans low (5 , refl)) A.rim-connected)
          (raw (S₊∙ 19) (off 18 d off₁₉)))
        (raw (S₊∙ 10) (off 9 (suc d) off₁₀)))

    second : Gap (2 + d) (typ (Ω (Ω (S₊∙ 12))))
    second = by-map (2 + d) (fst (Ω→ B.read))
      (isConnectedFun≤ (3 + d) 32 _ (≤-trans high (8 , refl)) (isConnectedΩ^→ 32 1 B.read B.read-connected))
      (step (Ω→ B.bottom) (isConnectedSubtr 6 5 (isConnectedPath 11 (sphereConnected 11) _ _))
        (isConnectedFun≤ 19 21 _ (2 , refl) (isConnectedΩ^→ 21 1 B.bottom
          (inrConnected 22 (λ _ → tt) (fold⋁ ∘ B.J₂.W)
            (isConnected→isConnectedFun 22 (isConnectedRetractFromIso 22
              (IsoSphereJoin 10 10) (sphereConnected 21))))))
        (by-map (suc d) (fst (fst e)) (isEquiv→isConnected _ (snd (fst e)) (2 + d))
          (by-map (suc d) (fst (Ω→ B.rim)) (isConnectedFun≤ (2 + d) 30 _ (≤-trans low (7 , refl))
            (isConnectedΩ^→ 30 1 B.rim B.rim-connected))
            (by-map (suc d) (toSusp (S₊∙ 20))
              (isConnectedFun≤ (2 + d) 40 _ (≤-trans low (17 , refl)) (isConnectedσ 19 {A = S₊∙ 20} (sphereConnected 20)))
              (raw (S₊∙ 20) (off 19 d off₂₀))))) first)
      where
      e : Ω (fiber∙ B.bottom) ≃∙ fiber∙ (Ω→ B.bottom)
      e = loop-fiber-equivalence 1 B.bottom

module In22 = Range 20 4 refl (1 , refl) (1 , refl) (1 , refl)
  (λ p → <→≢ (1 , refl) (sym p)) (λ p → <→≢ (0 , refl) (sym p))
  (λ p → <→≢ (11 , refl) (sym p))
module In23 = Range 21 5 refl (0 , refl) (0 , refl) (0 , refl)
  (λ p → <→≢ (2 , refl) (sym p)) (λ p → <→≢ (1 , refl) (sym p))
  (λ p → <→≢ (12 , refl) (sym p))

module Attachment (w : S₊∙ 23 →∙ S₊∙ 12) where
  module C = PointedArrow w
  private
    j = C.quotient
    high = isConnected→isConnectedFun 24 (sphereConnected 23)
    module Ex = BlakersMassey□ (λ _ → tt) (fst w) 23 11 high
      (isConnectedFunCancel' (fst w) (λ _ → tt) 12
        (isConnected→isConnectedFun 13 (sphereConnected 12))
        (isConnected→isConnectedFun 12 (isConnectedSubtr 12 12 (sphereConnected 23))))

    compare : Iso (Σ (Unit × S₊ 12) Ex.PushoutPath×) (typ (fiber∙ j))
    Iso.fun compare ((tt , x) , p) = x , sym p
    Iso.inv compare (x , p) = (tt , x) , sym p
    Iso.sec compare _ = refl
    Iso.ret compare _ = refl

    rim : S₊∙ 23 →∙ fiber∙ j
    rim = Iso.fun compare ∘ Ex.toPullback ,
      cong (λ p → fst w (pt (S₊∙ 23)) , p) (lUnit (sym (push (pt (S₊∙ 23)))))
      ∙ ΣPathP (snd w , λ i → cong inr (λ k → snd w (i ∧ ~ k)) ∙ sym (push (pt (S₊∙ 23))))

    abstract
      connected : isConnectedFun 34 (fst rim)
      connected = isConnectedComp _ _ 34 (isEquiv→isConnected _ (isoToIsEquiv compare) 34)
        Ex.isConnected-toPullback

      small : Gap 22 (typ (fiber∙ (Ω^→ 2 j)))
      small = by-map 22 (fst (fst e)) (isEquiv→isConnected _ (snd (fst e)) 23)
        (by-map 22 (fst (Ω^→ 2 rim)) (isConnectedFun≤ 23 32 _ (9 , refl)
          (isConnectedΩ^→ 33 2 rim connected))
          (by-map 22 (fst (Ω→ (toSuspPointed (S₊∙ 22)))) (isConnectedFun≤ 23 43 _ (20 , refl)
            (isConnectedΩ^→ 43 1 (toSuspPointed (S₊∙ 22)) (isConnectedσ 21 {A = S₊∙ 22} (sphereConnected 22))))
            (by-map 22 (toSusp (S₊∙ 21)) (isConnectedFun≤ 23 42 _ (19 , refl)
              (isConnectedσ 20 {A = S₊∙ 21} (sphereConnected 21)))
              (raw (S₊∙ 21) (off 20 21 (λ p → <→≢ (0 , refl) (sym p)))))))
        where
        e : Ω (Ω (fiber∙ j)) ≃∙ fiber∙ (Ω^→ 2 j)
        e = loop-fiber-equivalence 2 j

  X = Ω (Ω C.Cofiber)
  abstract
    loops : Reduced 23 X
    loops = reduced X (In23.step (Ω^→ 2 j)
      (isConnectedSubtr 6 5 (isConnectedPath 11 (isConnectedPath 12 (sphereConnected 12) _ _) _ _))
      (isConnectedFun≤ 19 22 _ (3 , refl) (isConnectedΩ^→ 23 2 j (inrConnected 24 _ (fst w) high)))
      small In23.second)

    gap : Reduced 25 (Susp∙ (typ (Susp∙ (typ X))))
    gap = suspend 24 (Susp∙ (typ X)) (suspend 23 X loops)
