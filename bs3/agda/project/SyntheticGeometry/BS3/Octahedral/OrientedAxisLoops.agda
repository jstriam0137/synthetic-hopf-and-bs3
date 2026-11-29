{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.OrientedAxisLoops where

-- Concrete oriented marking covers of the actual octahedral frame
-- family, including the actual quarter-turn normal-generation theorem.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.Truncation using (∣_∣ₕ)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import SyntheticGeometry.BS3.AxisFrames using (connected-sigma)
open import SyntheticGeometry.BS3.FamilyNormalGeneration
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection using (check-equality)
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as BO
import SyntheticGeometry.BS3.Octahedral.Action as A
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.NormalGeneration as N

pole : A.Vertex
pole = A.z-axis , true

private
  exponent : A.Axis → ℕ
  exponent fzero = 1
  exponent (fsuc fzero) = 2
  exponent (fsuc (fsuc fzero)) = 0
  exponent (fsuc (fsuc (fsuc ())))

carry-to : A.Vertex → R.Rotation
carry-to (i , s) = R.quotient
  (BO.multiply (BO.power BO.c (exponent i)) (if s then BO.identity else BO.u))

reaches : (v : A.Vertex) → R.act (carry-to v) pole ≡ v
reaches = check-equality A.vertex-exhaustion A.vertex-eqb A.vertex-eqb-sound
  (λ v → R.act (carry-to v) pole) (idfun A.Vertex) refl

chosen : C.Vertices C.origin
chosen = invEq C.vertices-at-origin pole

BasedMarks : Type₁
BasedMarks = Σ C.Base C.Vertices

private
  origin-path : (v : C.Vertices C.origin) → Path BasedMarks (C.origin , chosen) (C.origin , v)
  origin-path v = ΣPathP (C.T.turn (carry-to (C.vertices-at-origin .fst v)) , toPathP
    (sym (retEq C.vertices-at-origin _)
      ∙ cong (invEq C.vertices-at-origin)
        (C.vertex-monodromy (carry-to (C.vertices-at-origin .fst v)) chosen
        ∙ cong (R.act (carry-to (C.vertices-at-origin .fst v))) (secEq C.vertices-at-origin pole)
        ∙ reaches (C.vertices-at-origin .fst v))
      ∙ retEq C.vertices-at-origin v))

  to-mark : (U : C.Base) (v : C.Vertices U)
    → ∣_∣ₕ {A = BasedMarks} {n = 2} (C.origin , chosen) ≡ ∣ U , v ∣ₕ
  to-mark U = PT.rec (isPropΠ (λ v → Trunc.isOfHLevelTrunc 2 _ _))
    (λ p → subst (λ U → (v : C.Vertices U) →
      ∣_∣ₕ {A = BasedMarks} {n = 2} (C.origin , chosen) ≡ ∣ U , v ∣ₕ) p
      (λ v → cong ∣_∣ₕ (origin-path v))) (C.T.path-from-origin U)

connected-marks : isConnected 2 BasedMarks
connected-marks .fst = ∣ C.origin , chosen ∣ₕ
connected-marks .snd = Trunc.elim
  (λ x → isOfHLevelPath 2 (Trunc.isOfHLevelTrunc 2) _ _) (λ { (U , v) → to-mark U v })

Oriented : Type₁
Oriented = Σ[ w ∈ F.Frames ] C.Vertices (w .fst)

private
  interchange : Iso (Σ[ m ∈ BasedMarks ] F.FramesAt (m .fst)) Oriented
  interchange .Iso.fun ((U , v) , t) = (U , t) , v
  interchange .Iso.inv ((U , t) , v) = (U , v) , t
  interchange .Iso.sec _ = refl
  interchange .Iso.ret _ = refl

oriented-connected : isConnected 2 Oriented
oriented-connected = isConnectedRetractFromIso 2 (invIso interchange)
  (connected-sigma (λ m → F.FramesAt (m .fst)) 2 connected-marks (λ m → F.frames-at-connected (m .fst)))

module Based (t : F.FramesAt C.origin) where
  w : F.Frames
  w = C.origin , t

  m : Oriented
  m = w , chosen

  module Lifted = Family R.rotation-group R.act F.FramesAt F.frames-at-connected t chosen
    (C.vertices-at-origin .snd)

  private
    fix-id : R.act (R.inverse R.identity) (C.vertices-at-origin .fst chosen)
      ≡ C.vertices-at-origin .fst chosen
    fix-id = cong (R.act (R.inverse R.identity)) (secEq C.vertices-at-origin pole)
      ∙ sym (secEq C.vertices-at-origin pole)

    fix-quarter : R.act (R.inverse N.quarter) (C.vertices-at-origin .fst chosen)
      ≡ C.vertices-at-origin .fst chosen
    fix-quarter = cong (R.act (R.inverse N.quarter)) (secEq C.vertices-at-origin pole)
      ∙ sym (secEq C.vertices-at-origin pole)

  oriented-stabilizer-normally-generates : {ℓ : Level} {K : Group ℓ}
    → (f : GroupHom (πGr 0 (F.Frames , w)) K)
    → ((p : m ≡ m) → f .fst ST.∣ cong fst p ∣₂ ≡ GroupStr.1g (K .snd))
    → (x : πGr 0 (F.Frames , w) .fst) → f .fst x ≡ GroupStr.1g (K .snd)
  oriented-stabilizer-normally-generates f kill = Lifted.Kill.normal-generation-on-family f kill
    N.quarter N.quarter-normally-generates fix-id fix-quarter
