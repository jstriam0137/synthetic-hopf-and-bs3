{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaNuSection where

-- Read multiplication by the marked quaternionic Hopf class in
-- the sphere-spectrum section through degree seventeen.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (G; class; from-base)
open import SpectrumPairings using (read; module Pair)
open import MarkedRightProduct using (module Right; read-raised)
open import DyadicPowers using (module Op)
open import HopfWitnesses using () renaming (ν to hopf)
import IndexedSuspensions as I
open import SuspensionComposition using (raise)
import FourteenStable as Fourteen
import EtaStarSection as Eta
import EtaStarStable as Star
import KappaNuSphere as K
import KappaNuStable as Survives
open ST using (∣_∣₂)
open IsGroupHom

X = G 14 3
Y = G 17 0
E = G 3 14
up = read 14 3 30
right = read 3 14 54
target = Eta.target
module Pairing = Pair 58 61 (S₊∙ 46) up right (invGroupEquiv target)
ν = class 3 14 (raise 6 3 1 hopf)
κ = Fourteen.Section.kappa-at 3
σ² = Fourteen.Section.square-at 3
product : GroupHom X Y
product = Pairing.by-right ν
κν = fst product κ
private
  module A = GroupStr (snd Y)
  module B = GroupStr (snd X)
  module C = GroupStr (snd K.Y)
  ν₅₉ = raise 6 3 55 hopf

  abstract
    right-class : fst (fst right) ν ≡ ∣ ν₅₉ ∣₂
    right-class = I.Classes.unpack 61 58 _ _ (read-raised 3 14 54 (raise 6 3 1 hopf))
      ∙ cong ∣_∣₂ (sym (I.Maps.unpack 61 58 ν₅₉
        (raise 7 4 54 (raise 6 3 1 hopf)) (I.combine 6 3 1 54 hopf)))

    input : (x : fst (Stem.G 14 0)) → fst (fst up) (fst (fst (from-base 14 3)) x) ≡
      fst (fst (Stem.stabilize 14 30)) x
    input x = cong (fst (fst (Stem.stabilize 14 30))) (retEq (fst (from-base 14 3)) x)

    monic : {x y : fst Y} → fst (fst target) x ≡ fst (fst target) y → x ≡ y
    monic {x} {y} h = sym (retEq (fst target) x) ∙ cong (invEq (fst target)) h ∙ retEq (fst target) y

  module Reading = Right 58 61 (S₊∙ 46) up right target ν ν₅₉ right-class

abstract
  evaluate : (x : fst X) →
    fst (fst target) (fst product x) ≡ fst K.by-nu (fst (fst up) x)
  evaluate = Reading.evaluate

  marked : fst (fst target) κν ≡ K.κν
  marked = evaluate κ ∙ cong (fst K.by-nu) (input Fourteen.κ)

  vanishes : isInKer product σ²
  vanishes = monic {x = fst product σ²} {y = A.1g}
    (evaluate σ² ∙ cong (fst K.by-nu) (input Fourteen.σ²) ∙ K.vanishes ∙ sym (pres1 (snd target)))

  nonzero : ¬ (κν ≡ A.1g)
  nonzero h = Survives.nonzero (sym marked ∙ cong (fst (fst target)) h ∙ pres1 (snd target))

  period : Op.twice Y κν ≡ A.1g
  period = monic {x = Op.twice Y κν} {y = A.1g}
    (pres· (snd target) κν κν ∙ cong (Op.twice K.Y) marked ∙ Survives.period ∙ sym (pres1 (snd target)))

  cases : (x : fst X) → (fst product x ≡ A.1g) ⊎ (fst product x ≡ κν)
  cases x = decide (K.cases (fst (fst up) x))
    where
    decide : (fst K.by-nu (fst (fst up) x) ≡ C.1g) ⊎ (fst K.by-nu (fst (fst up) x) ≡ K.κν) →
      (fst product x ≡ A.1g) ⊎ (fst product x ≡ κν)
    decide (inl p) = inl (monic {x = fst product x} {y = A.1g} (evaluate x ∙ p ∙ sym (pres1 (snd target))))
    decide (inr p) = inr (monic {x = fst product x} {y = κν} (evaluate x ∙ p ∙ sym marked))

  independent : T.∥ Σ[ x ∈ fst Eta.X ] Eta.Member x × (¬ isInKer Eta.product x)
    × (¬ (fst Eta.product x ≡ κν)) ∥₁
  independent = T.map (λ { (v , m , nz , different) → invEq (fst Eta.up) v ,
    subst Star.InBracket (sym (secEq (fst Eta.up) v)) m ,
    (λ h → nz (sym (Eta.read-product v) ∙ cong (fst (fst target)) h ∙ pres1 (snd target))) ,
    (λ h → different (sym (Eta.read-product v) ∙ cong (fst (fst target)) h ∙ marked)) })
    Survives.independent
