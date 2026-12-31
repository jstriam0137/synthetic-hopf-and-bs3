{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeFifthShift where

-- The two possible third readings have fourth squares with
-- explicit Bockstein primitives. The relation already holds on G,
-- with the two error terms precisely the defining equations of U.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Base
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import AdamsTerms using (H; module At)

import ProbeAdem

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Nat using (zero)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import Cubical.Data.Bool using (if_then_else_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import TowerProbe using (G; p; a; v; r)
open import TowerProbeEquations using (module C; module I; module From)
open import TwentyRelativeDomain using (add)
open import TowerProbeLines using (gap60; gap58)
import ProbeFibreProjection

ninth : fst (H G 60)
ninth = SqRed⁺ 51 9 ∣ v ∣₂
obstruction : fst (H G 63)
obstruction = AbGroupStr._+_ (snd (H G 63))
  (SqRed⁺ 51 12 (SqRed⁺ 48 3 ∣ r ∣₂)) (SqRed⁺ 53 10 (SqRed⁺ 51 2 ∣ v ∣₂))

private
  module A = AbGroupStr (snd (H G 64))
  module B = AbGroupStr (snd (H G 60))
  module D = ProbeAdem.Fifth G using (axis48; axis51; mixed; ninth)

  S = SqRed⁺Hom {A = G} 60 4
  T₀ = compGroupHom (SqRed⁺Hom {A = G} 55 3) (SqRed⁺Hom 58 6)
  M = compGroupHom (SqRed⁺Hom {A = G} 51 3) (SqRed⁺Hom 54 6)
  N = compGroupHom (SqRed⁺Hom {A = G} 51 4) T₀
  z = SqRed⁺ 48 3 ∣ r ∣₂
  u = SqRed⁺ 54 6 (SqRed⁺ 52 2 C.y)
  t = SqRed⁺ 52 8 C.y

  abstract
    on-P : fst M ∣ a ∘∙ p ∣₂ ≡ B.0g
    on-P = sym (SqRed⁺-natural 54 6 p (SqRed⁺ 51 3 ∣ a ∣₂)
        ∙ cong (SqRed⁺ 54 6) (SqRed⁺-natural 51 3 p ∣ a ∣₂))
      ∙ cong (coHomFun∙ 60 p) (gap60 _) ∙ pres1 (snd (coHomHom∙ 60 p))

    on-P′ : fst N ∣ a ∘∙ p ∣₂ ≡ A.0g
    on-P′ = cong (SqRed⁺ 58 6)
      (sym (SqRed⁺-natural 55 3 p (SqRed⁺ 51 4 ∣ a ∣₂)
        ∙ cong (SqRed⁺ 55 3) (SqRed⁺-natural 51 4 p ∣ a ∣₂))
        ∙ cong (coHomFun∙ 58 p) (gap58 _) ∙ pres1 (snd (coHomHom∙ 58 p)))
      ∙ pres1 (snd (SqRed⁺Hom {A = G} 58 6))

    m : SqRed⁺ 60 4 C.m ≡ (fst S u A.+ fst S t) A.+ fst S (fst M z)
    m = pres· (snd S) u (C.z B.+ t)
      ∙ cong (fst S u A.+_) (cong (fst S) (B.+Comm C.z t)
        ∙ pres· (snd S) t C.z
        ∙ cong (fst S t A.+_) (cong (fst S) (pres· (snd M) ∣ a ∘∙ p ∣₂ z
          ∙ cong (B._+ fst M z) on-P ∙ B.+IdL _)))
      ∙ A.+Assoc _ _ _

    h : fst T₀ C.h ≡ fst N z
    h = pres· (snd T₀) (SqRed⁺ 52 3 C.y) (SqRed⁺ 51 4 ∣ TowerProbe.x ∣₂)
      ∙ cong₂ A._+_ (D.mixed ∣ v ∣₂)
        (pres· (snd N) ∣ a ∘∙ p ∣₂ z ∙ cong (A._+ fst N z) on-P′ ∙ A.+IdL _)
      ∙ A.+IdL _

module H₆₄ = AbGroupStr (snd (H G 64))

abstract
  relation : SqRed⁺ 60 4 C.m H₆₄.+ SqRed⁺ 58 6 (SqRed⁺ 55 3 C.h) ≡
    SqRed⁺ 60 4 ninth H₆₄.+ SqRed⁺ 63 1 obstruction
  relation = cong₂ A._+_ m h ∙ sym (A.+Assoc _ _ _)
    ∙ cong₂ A._+_ (sym (D.axis51 ∣ v ∣₂) ∙ D.ninth ∣ v ∣₂) (sym (D.axis48 ∣ r ∣₂))
    ∙ sym (A.+Assoc _ _ _) ∙ cong (SqRed⁺ 60 4 ninth A.+_)
      (A.+Comm _ _ ∙ sym (pres· (snd (SqRed⁺Hom {A = G} 63 1))
        (SqRed⁺ 51 12 z) (SqRed⁺ 53 10 (SqRed⁺ 51 2 ∣ v ∣₂))))

module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  open From c public
  module R = ProbeFibreProjection.On c e using (pull; fourth; low)
  module W = AbGroupStr (snd (H U 64))

  Q : U →∙ K 63
  Q = add 63 (Sq⁺∙ 51 12 ∘∙ (Sq⁺∙ 48 3 ∘∙ (r ∘∙ to-G)))
    (Sq⁺∙ 53 10 ∘∙ (Sq⁺∙ 51 2 ∘∙ (v ∘∙ to-G)))
  Q₀ : Bool → U →∙ K 63
  Q₀ true = Q
  Q₀ false = const∙ _ _
  ninth₀ : Bool → fst (H U 60)
  ninth₀ b = if b then R.pull 60 ninth else 0ₕ∙ 60

  abstract
    reads : ∣ Q ∣₂ ≡ R.pull 63 obstruction
    reads = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl)

    pair : (SqRed⁺ 60 4 (R.pull 60 ninth) W.+ SqRed⁺ 63 1 ∣ Q ∣₂) ≡ W.0g
    pair = cong₂ W._+_ (sym (SqRed⁺-natural 60 4 to-G ninth))
        (cong (SqRed⁺ 63 1) reads ∙ sym (SqRed⁺-natural 63 1 to-G obstruction))
      ∙ sym (pres· (snd (coHomHom∙ 64 to-G)) (SqRed⁺ 60 4 ninth) (SqRed⁺ 63 1 obstruction))
      ∙ cong (R.pull 64) (sym relation)
      ∙ pres· (snd (coHomHom∙ 64 to-G)) (SqRed⁺ 60 4 C.m) (fst T₀ C.h)
      ∙ cong₂ W._+_ R.fourth
        (SqRed⁺-natural 58 6 to-G (SqRed⁺ 55 3 C.h)
        ∙ cong (SqRed⁺ 58 6) (SqRed⁺-natural 55 3 to-G C.h ∙ cong (SqRed⁺ 55 3) R.low
          ∙ pres1 (snd (SqRed⁺Hom {A = U} 55 3)))
        ∙ pres1 (snd (SqRed⁺Hom {A = U} 58 6)))
      ∙ W.+IdL _

    matches : (b : Bool) → SqRed⁺ 63 1 ∣ Q₀ b ∣₂ ≡ SqRed⁺ 60 4 (ninth₀ b)
    matches false = pres1 (snd (SqRed⁺Hom {A = U} 63 1))
      ∙ sym (pres1 (snd (SqRed⁺Hom {A = U} 60 4)))
    matches true = sym (W.+IdL _) ∙ cong (W._+ SqRed⁺ 63 1 ∣ Q ∣₂) (sym (At.red-two U 64 y))
      ∙ sym (W.+Assoc _ _ _) ∙ cong (y W.+_) pair ∙ W.+IdR _
      where
      y : fst (H U 64)
      y = SqRed⁺ 60 4 (ninth₀ true)
