{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.ProjectiveDescent where

-- Marked descent on the literal BAut(Bool) triple-join projective plane.
-- Its seam is the complete equator-turn equation from the original
-- supplement; no path is truncated or replaced by endpoint values.
open import Cubical.Foundations.Prelude hiding (Square; lift)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square; Square→compPath)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.Join as J
open import SyntheticGeometry.BS3.ProjectivePlane
open import SyntheticGeometry.BS3.Polar.PlaneCofiber
open import SyntheticGeometry.BS3.Selected.ProjectiveMonodromy
  using (northmark; southmark; switch; V; moving; forget; equator-turn)

Q : Type₀
Q = Square two-point-origin

-- The complete marked naturality square holds for every coefficient
-- map, without any assumptions on the target's homotopy level.
module Read {ℓ : Level} {R : Type ℓ} (f : Plane → R) where
  pole : Marked → R
  pole (T , s) = f (T , J.inl s)
  equator : Line → R
  equator (T , q) = f (T , J.inr q)
  radius : (z : Σ Marked V) → pole (z .fst) ≡ equator (forget z)
  radius ((T , s) , q) = cong (λ z → f (T , z)) (J.push s q)
  hemispheres : (q : Q)
    → radius (northmark , q) ∙ cong equator (equator-turn q)
      ≡ cong pole switch ∙ radius (southmark , q)
  hemispheres q = sym (Square→compPath (λ i j → radius (moving q i) j))

module Descent {ℓ : Level} {R : Type ℓ}
  (h : J.join Bool Q → R) (G : Line → R)
  (on-equator : (q : Q) → h (J.inr q) ≡ G (cover q))
  (poles : h (J.inl true) ≡ h (J.inl false)) where

  cap : (q : Q) → h (J.inl true) ≡ G (cover q)
  cap q = cong h (J.push true q) ∙ on-equator q
  other : (q : Q) → h (J.inl false) ≡ G (cover q)
  other q = cong h (J.push false q) ∙ on-equator q

  module Seam (seam : (q : Q) → cap q ∙ cong G (equator-turn q) ≡ poles ∙ other q) where
    private
      P : Marked → Type ℓ
      P m = (q : V m) → h (J.inl true) ≡ G (m .fst , q)

    radial : (m : Marked) → P m
    radial m = subst P (marked-contractible .snd m) cap

    radial-north : (q : Q) → radial northmark q ≡ cap q
    radial-north q = cong (λ f → f q)
      (cong (λ p → subst P p cap)
        (isContr→isOfHLevel 2 marked-contractible northmark northmark
          (marked-contractible .snd northmark) refl)
        ∙ transportRefl cap)

    radial-south : (q : Q) → radial southmark q ≡ poles ∙ other q
    radial-south q = lUnit (radial southmark q)
      ∙ Square→compPath (λ i j → radial (moving q i .fst) (moving q i .snd) j)
      ∙ cong (_∙ cong G (equator-turn q)) (radial-north q)
      ∙ seam q

    raw : (T : TwoPointSets) → plane-family T → R
    raw T (J.inl s) = h (J.inl true)
    raw T (J.inr q) = G (T , q)
    raw T (J.push s q i) = radial (T , s) q i

    extension : Plane → R
    extension (T , z) = raw T z

    private
      cancel-end : {x y z : R} (p : x ≡ y) (q : y ≡ z)
        → (p ∙ q) ∙ sym q ≡ p
      cancel-end p q = sym (assoc p q (sym q))
        ∙ cong (p ∙_) (rCancel q) ∙ sym (rUnit p)

      north-edge : (q : Q)
        → radial northmark q ∙ sym (on-equator q) ≡ refl ∙ cong h (J.push true q)
      north-edge q = cong (_∙ sym (on-equator q)) (radial-north q)
        ∙ cancel-end (cong h (J.push true q)) (on-equator q)
        ∙ lUnit (cong h (J.push true q))

      south-edge : (q : Q)
        → radial southmark q ∙ sym (on-equator q) ≡ poles ∙ cong h (J.push false q)
      south-edge q = cong (_∙ sym (on-equator q)) (radial-south q)
        ∙ sym (assoc poles (other q) (sym (on-equator q)))
        ∙ cong (poles ∙_) (cancel-end (cong h (J.push false q)) (on-equator q))

    read-sphere : (z : J.join Bool Q) → raw two-point-origin z ≡ h z
    read-sphere (J.inl true) = refl
    read-sphere (J.inl false) = poles
    read-sphere (J.inr q) = sym (on-equator q)
    read-sphere (J.push true q i) j = compPath→Square (north-edge q) i j
    read-sphere (J.push false q i) j = compPath→Square (south-edge q) i j

    on-cover : (s : S₊ 2)
      → extension (axis-sphere-to-plane s) ≡ h (sphere-to-plane-fiber .fst s)
    on-cover s = read-sphere (sphere-to-plane-fiber .fst s)

-- The same fiberwise descent used for projected multiplication, with
-- every actual projection calibration retained in the result.
module Action {ℓC ℓS ℓI ℓF : Level}
  (C : Type ℓC) (S : Type ℓS) (I : Type ℓI) (F : I → Type ℓF) (i : I)
  (surface : Σ I F ≃ S) (coordinate : C → F i) (projection : C → S)
  (multiply : C → C → C) (operation : C → (j : I) → F j → F j)
  (calibration : (x : C) → surface .fst (i , coordinate x) ≡ projection x)
  (operation-beta : (a x : C) → operation a i (coordinate x) ≡ coordinate (multiply a x)) where

  lift : C → Σ I F → Σ I F
  lift a (j , z) = j , operation a j z
  action : C → S → S
  action a s = surface .fst (lift a (invEq surface s))
  action-beta : (a x : C) → action a (projection x) ≡ projection (multiply a x)
  action-beta a x = cong (surface .fst ∘ lift a)
      (cong (invEq surface) (sym (calibration x)) ∙ retEq surface (i , coordinate x))
    ∙ cong (λ z → surface .fst (i , z)) (operation-beta a x)
    ∙ calibration (multiply a x)
