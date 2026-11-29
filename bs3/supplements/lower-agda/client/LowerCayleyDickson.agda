{-# OPTIONS --safe --cubical --guardedness #-}
module LowerCayleyDickson where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Sigma
open import Cubical.HITs.S1 using (S¹; base; loop; _·_; isGroupoidS¹)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.GroupStructure using (coHomFun)
import Cubical.Data.Empty as E
import Cubical.HITs.Join as J
import Cubical.HITs.Sn.Properties as Sn
import Cubical.HITs.Susp as S
import Cubical.HITs.Truncation as Tr
import Cubical.Homotopy.WedgeConnectivity as W
import SyntheticGeometry.BS3.CayleyDickson as CD
import SyntheticGeometry.BS3.HopfJoin as Hopf
import RankOne.CircleDelooping as Circle
import RankOne.Generator as Gen

Sign = S.Susp E.⊥

poles : ∀ {ℓ} {P : Sign → Type ℓ} → P S.north → P S.south → (x : Sign) → P x
poles n s S.north = n
poles n s S.south = s
poles n s (S.merid () i)

times : Sign → Sign → Sign
times = poles (λ x → x) S.invSusp

seed : CD.Imaginaroid E.⊥
CD.Imaginaroid.reflect seed = E.rec
CD.Imaginaroid.reflect-involutive seed ()
CD.Imaginaroid.multiply seed = times
CD.Imaginaroid.unit-left seed x = refl
CD.Imaginaroid.unit-right seed = poles refl refl
CD.Imaginaroid.factor-negative seed = poles (poles refl refl) (poles refl refl)
CD.Imaginaroid.conjugate-inverse seed = poles refl refl
CD.Imaginaroid.conjugate-product seed = poles (poles refl refl) (poles refl refl)

assoc : (x y z : Sign) → times (times x y) z ≡ times x (times y z)
assoc = poles (λ y z → refl)
  (poles (λ z → refl) (poles refl refl))

module Doubled = CD.Double E.⊥ seed assoc

signIso : Iso Sign Bool
signIso = invIso S.BoolIsoSusp⊥

coordinate : Doubled.Space ≃ S¹
coordinate = compEquiv (isoToEquiv (J.Iso→joinIso signIso signIso)) (joinSphereEquiv∙ 0 0 .fst)

private
  X : Pointed ℓ-zero
  X = Doubled.Space , J.inl S.north
  connected = isConnectedRetractFromIso 2 (equivToIso coordinate) (Sn.sphereConnected 1)
  read = coordinate .fst
  comparison : Doubled.Space → Doubled.Space → TypeOfHLevel ℓ-zero 2
  comparison a b = (read (Doubled.multiply a b) ≡ read a · read b) , isGroupoidS¹ _ _
  right-axis : (a : Doubled.Space) → comparison a (pt X) .fst
  right-axis a = cong read (Doubled.unit-right a) ∙ sym (Sn.rUnitS¹ (read a))
  left-axis : (b : Doubled.Space) → comparison (pt X) b .fst
  left-axis b = cong read (Doubled.unit-left b) ∙ refl

module Axes = W.WedgeConnectivity 1 1 X connected X connected comparison right-axis left-axis refl

multiply : S¹ → S¹ → S¹
multiply a b = coordinate .fst (Doubled.multiply (invEq coordinate a) (invEq coordinate b))

agrees : (a b : S¹) → multiply a b ≡ a · b
agrees a b = Axes.extension (invEq coordinate a) (invEq coordinate b)
  ∙ cong₂ _·_ (secEq coordinate a) (secEq coordinate b)

module H = Hopf.Construction (S₊∙ 1) multiply (agrees base)
  (λ a → agrees a base ∙ Sn.rUnitS¹ a) (Sn.sphereConnected 1)

module Clutch = Circle.Clutch (idEquiv S¹) H.left (λ a u → agrees a u ∙ Sn.commS¹ a u)

private
  align : (z : S₊ 2) → H.Family z ≡ Clutch.Family z
  align S.north = refl
  align S.south = refl
  align (S.merid a i) = refl

  calibration : (z : S₊ 2) → Clutch.classifying-map z ≡ Gen.sphere-classifier z
  calibration S.north = refl
  calibration S.south = refl
  calibration (S.merid a i) = refl

family : (z : S₊ 2) → H.Family z ≃ Circle.Universal (Gen.sphere-classifier z)
family z = compEquiv (pathToEquiv (align z))
  (compEquiv (Clutch.pullback z) (pathToEquiv (cong Circle.Universal (calibration z))))

total-sphere : Σ (S₊ 2) H.Family ≃ S₊ 3
total-sphere = compEquiv H.total-join (joinSphereEquiv∙ 1 1 .fst)

projection : S₊ 3 → S₊ 2
projection x = fst (invEq total-sphere x)

total-over : S₊ 3 ≃ Σ (S₊ 2) (λ z → Circle.Universal (Gen.sphere-classifier z))
total-over = compEquiv (invEquiv total-sphere) (Σ-cong-equiv-snd family)

over-base : (x : S₊ 3) → fst (total-over .fst x) ≡ projection x
over-base x = refl

first-Chern-number : Gen.number (coHomFun 2 Clutch.classifying-map Circle.first-Chern) ≡ pos 1
first-Chern-number = cong (λ f → Gen.number (coHomFun 2 f Circle.first-Chern)) (funExt calibration)
  ∙ Gen.universal-class-on-sphere
