{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MarkedHighNull where

-- The marked double-loop comparison for the integral column in degree
-- 47 and an arbitrary second column in degree 51.  Its preferred null
-- also fixes the two lowest third-layer coordinates.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn using (S₊∙)

private module MarkedSphereCone where
  -- Cone on the bottom sphere of an integral Eilenberg–Mac Lane
  -- space with high parameters.  Giving a null on the bottom sphere
  -- rigidifies all lifts whose fibres stop in the next degree.

  open import Cubical.Foundations.HLevels
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Unit using (Unit; tt)
  open import Cubical.Data.Sigma using (_×_)
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Connected
  open import Cubical.ZCohomology.Base using (coHomK-ptd)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
  open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)

  module Axis (d : ℕ) (Y : Pointed₀) (c : isConnected (4 + d) (typ Y)) where
    S = S₊∙ (suc d)
    Z = coHomK-ptd (suc d)
    B : Pointed₀
    B = (typ Z × typ Y) , (pt Z , pt Y)
    i : S →∙ B
    i = (λ x → Tr.∣ x ∣ , pt Y) , refl

    private
      abstract
        first : isConnectedFun (3 + d) {A = typ S} {B = typ Z × Unit} (λ x → Tr.∣ x ∣ , tt)
        first = elim.isConnectedPrecompose _ (3 + d) λ P →
          (λ f y → Tr.elim {B = λ z → fst (P (z , tt))} (λ z → snd (P (z , tt))) f (fst y))
          , (λ f → refl)

    abstract
      connected : isConnectedFun (3 + d) (fst i)
      connected = isConnectedComp _ _ (3 + d)
        (isConnected-map-× {A = typ Z} (3 + d) _ (isConnectedPoint (3 + d) c (pt Y)))
        first

    open PointedArrow i public using (Cofiber; quotient; specified-extension; specified-extension-codomain)

    abstract
      cone-connected : isConnected (4 + d) (typ Cofiber)
      cone-connected = isConnectedCofib (2 + d) {f = fst i} connected

      low : {D : Pointed₀} → isOfHLevel (4 + d) (typ D) → isProp (Cofiber →∙ D)
      low {D} h = isConnected→∙ {A = Cofiber} {B = D} (4 + d) 0 cone-connected
        (subst (λ j → isOfHLevel j (typ D)) (sym (Cubical.Data.Nat.+-zero (4 + d))) h)

open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
import Cubical.Data.Nat
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import MarkedAdjointBoundary using (boundary; adj; suspend; Σ₊)
open import MarkedSecondLayer using (K; H; L; O; trim)
import MarkedAdjointBoundary as Boundary
import MarkedSecondLayer as Layer

module Mark = MarkedSphereCone.Axis 46 (K 51)
  (isConnectedSubtr 50 2 (isConnectedEM {G' = ℤ/2} 51))
open Mark public using (Z; B; i)

pair : {W : Pointed₀} → (W →∙ Z) → (W →∙ K 51) → W →∙ B
pair u v = (λ x → fst u x , fst v x) , λ j → snd u j , snd v j

module Given {X F : Pointed₀} (q : X →∙ F) (v : Σ₊ (Σ₊ B) →∙ F)
  (p : fiber∙ q →∙ L) (o : fiber∙ p →∙ O) where
  module J = Layer.Projection p o
  open J public using (letter; reads)

  j : Σ₊ B →∙ fiber∙ q
  j = boundary q ∘∙ adj v

  line : B →∙ Ω H
  line = trim ∘∙ (Ω→ p ∘∙ adj j)

  Test : (S₊∙ 49 →∙ X) → Type
  Test ν = v ∘∙ suspend (suspend i) ≡ q ∘∙ ν

  module At (ν : S₊∙ 49 →∙ X) (e : Test ν) where
    module A = Boundary.On i q v ν e
    module Upper = J.From Mark.Cofiber Mark.cone-connected A.extension

    abstract
      triangle : Upper.upper ∘∙ Mark.quotient ≡ line
      triangle = ∘∙-assoc trim (Ω→ p ∘∙ A.extension) Mark.quotient
        ∙ cong (trim ∘∙_) (∘∙-assoc (Ω→ p) A.extension Mark.quotient
          ∙ cong (Ω→ p ∘∙_) A.reads)

      null : letter ∘∙ line ≡ const∙ _ _
      null = cong (letter ∘∙_) (sym triangle)
        ∙ sym (∘∙-assoc letter Upper.upper Mark.quotient)
        ∙ cong (_∘∙ Mark.quotient) Upper.vanishes
        ∙ constantPointed≡ _ refl

    pull : {W : Pointed₀} → W →∙ B → W →∙ Ω H
    pull t = line ∘∙ t

    abstract
      along : {W : Pointed₀} (t : W →∙ B) (h : W →∙ Ω H) →
        h ≡ line ∘∙ t → letter ∘∙ h ≡ const∙ _ _
      along t h a = cong (letter ∘∙_) a ∙ sym (∘∙-assoc letter line t)
        ∙ cong (_∘∙ t) null ∙ constantPointed≡ _ refl
