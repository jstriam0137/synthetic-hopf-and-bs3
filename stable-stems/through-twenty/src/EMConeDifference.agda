{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EMConeDifference where

-- The sum of two mod-two extensions across the same cone is
-- the connecting image of the track difference on the source.
-- We allow the old maps to agree by an unpointed homotopy.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop; cup-suspend)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-loop-standard; cup-suspension-standard)
open import HopfInvariantOne.Geometry.CofiberCounit using (connecting∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation using (squash₂)
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath; isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Data.Nat using (+-comm)
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (lUnitₖ; rUnitₖ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import AdamsTerms using (H)
import AdamsTerms

private module EMConeSquare where
  -- The clutching loop of two extensions over a cone, allowing a
  -- homotopy on the old space. The loop is read at the cone point.
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM+1→EM→ΩEM+1-gen; EM→ΩEM+1-gen-0ₖ)
  import EMTrackClass

  open IsGroupHom

  open import PointwiseAdem using (add)
  module At (k : ℕ) where
    module D = EMTrackClass.At ℤ/2 k
    open D using (δ; A; B; n)
    o : B
    o = 0ₖ (suc n)
    sh : (x : B) → x ≡ add (suc n) o x
    sh x = sym (lUnitₖ (suc n) x)
    twist : {x y : B} → (o ≡ x) → (o ≡ y) → x ≡ y → A
    twist p q h = δ (sym p) (h ∙ sym q)
    Goal : {x y : B} → (o ≡ x) → (o ≡ y) → x ≡ y → Type
    Goal {x} {y} p q h =
      PathP (λ i → sh o i ≡ (h ∙ sh y) i) p (cong₂ (add (suc n)) (cup-loop n (twist p q h)) q)
    abstract
      reads : {x y : B} (p : o ≡ x) (q : o ≡ y) (h : x ≡ y) →
        cup-loop n (twist p q h) ≡ p ∙ h ∙ sym q
      reads p q h = (λ i → fst (cup-loop-standard n i) (twist p q h))
        ∙ sym (EM→ΩEM+1-gen-0ₖ n (twist p q h))
        ∙ ΩEM+1→EM→ΩEM+1-gen n o (p ∙ h ∙ sym q)
      unit : (h : o ≡ o) → Goal refl refl h
      unit h = doubleCompPath-filler (sym (sh o)) refl (h ∙ sh o) ▷
        (doubleCompPath-elim refl refl (h ∙ refl)
          ∙ cong (_∙ (h ∙ refl)) (sym (rUnit refl))
          ∙ sym (lUnit (h ∙ refl))
          ∙ sym (rUnit h)
          ∙ (λ i j → rUnitₖ (suc n) (h j) (~ i))
          ∙ cong (λ p → cong₂ (add (suc n)) p (refl {x = o})) (sym (reads refl refl h ∙ sym (lUnit (h ∙ refl)) ∙ sym (rUnit h))))
      square : {x y : B} (p : o ≡ x) (q : o ≡ y) (h : x ≡ y) → Goal p q h
      square p = J (λ x p → {y : B} (q : o ≡ y) (h : x ≡ y) → Goal p q h)
        (λ q → J (λ y q → (h : o ≡ y) → Goal refl q h) unit q) p

open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)

import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
open IsGroupHom

open import PointwiseAdem using (add)
open import HopfInvariantOne.Geometry.CofiberCounit using (cofiber-extension∙)

module At (k : ℕ) {X Y : Pointed₀} (f : X →∙ Y) where
  module A = EMConeSquare.At k
  module D = A.D
  open D using (n; B)
  open A using (o)
  module Cone = PointedArrow f
  open Cone using (Cofiber)
  module G = AbGroupStr (snd (H Cofiber (suc n)))
  K = EM∙ ℤ/2
  c = connecting∙ (fst f)
  ∂ = LES.Sequence.connecting f ℤ/2 n

  Null : (typ Y → B) → Type
  Null u = (x : typ X) → u (fst f x) ≡ o
  extend : (u : typ Y → B) → Null u → Cofiber →∙ K (suc n)
  extend u p = cofiber-extension∙ (fst f) o u (λ x → sym (p x))

  module Pair (u v : typ Y → B) (p : Null u) (q : Null v) (h : (y : typ Y) → u y ≡ v y) where
    a = extend u p
    b = extend v q
    w : typ X → D.A
    w x = D.δ (p x) (h (fst f x) ∙ q x)
    private
      module With (i : w (pt X) ≡ 0ₖ n) where
        j : X →∙ K n
        j = w , i
        d = cup-suspend n j ∘∙ c

        abstract
          path : (z : typ Cofiber) → fst a z ≡ add (suc n) (fst d z) (fst b z)
          path (inl tt) = A.sh o
          path (inr y) = h y ∙ A.sh (v y)
          path (push x l) r = A.square (sym (p x)) (sym (q x)) (h (fst f x)) r l

          formula : ∣ a ∣₂ ≡ fst ∂ (D.class X w) G.+ ∣ b ∣₂
          formula = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} (suc n)) (funExt path))
            ∙ cong (G._+ ∣ b ∣₂) (cong (coHomFun∙ (suc n) c) (cup-suspension-standard n ∣ j ∣₂)
              ∙ sym (cong (fst ∂) (D.pointed X j)))

    abstract
      formula : fst ∂ (D.class X w) ≡ ∣ a ∣₂ G.+ ∣ b ∣₂
      formula = T.rec (squash₂ _ _) (λ i → sym (cong (G._+ ∣ b ∣₂) (With.formula i)
        ∙ sym (G.+Assoc (fst ∂ (D.class X w)) ∣ b ∣₂ ∣ b ∣₂) ∙ cong (fst ∂ (D.class X w) G.+_) (AdamsTerms.At.red-two Cofiber (suc n) ∣ b ∣₂)
        ∙ G.+IdR (fst ∂ (D.class X w))))
        (inhabited (isConnectedPath 1 (isConnectedSubtr 2 k
          (subst (λ j → isConnected j D.A) (+-comm 2 k) (isConnectedEM {G' = ℤ/2} n)))
          (w (pt X)) (0ₖ n)))
