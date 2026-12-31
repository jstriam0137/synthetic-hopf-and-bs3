{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeIntegralEquation where

-- An integral lift of Sq³ Sq¹v + Sq⁴x. The projective summand
-- lifts by evenness, and both remaining terms are Bocksteins.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; Sq⁺∙; SqRed⁺Hom; SqRed⁺-natural)
open import AdamsTerms using (H; module At)
open import SteenrodOnClasses using (first-word)
open import TowerProbe using (P; G; p; v; r; x; w; a; b)
open import TowerProbeIntegral using (module I)
open import SuspendedProjectiveClass using (K)
import TowerProbeIntegral
import ProbeAdem
import ProjectiveAxisClasses
import IntegralFirstSquare
import IntegralModTwoSum
open ST using (∣_∣₂)
open IsGroupHom

module C = ProjectiveAxisClasses.Maps G x v w
module Addition = IntegralModTwoSum.At 54
module E = IntegralFirstSquare.Degree 52
private module Q = ProbeAdem.Front G

private
  module A = At (K 54)
  ι : fst (H (K 54) 54)
  ι = ∣ idfun∙ (K 54) ∣₂
  module R = AbGroupStr (snd (H G 55))
  module S = AbGroupStr (snd (H G 51))
  module F = AbGroupStr (snd (H G 52))

  abstract
    reads : ∣ I.s ∘∙ E.β ∣₂ ≡ SqRed⁺ 54 1 ι
    reads = E.reads ∙ A.R.faithful 55 _ _
      (first-word {X = K 54} {n = 54} ι ∙ sym (A.R.square 54 1 ι))

    pull : (f : G →∙ K 54) → ∣ I.s ∘∙ (E.β ∘∙ f) ∣₂ ≡ SqRed⁺ 54 1 ∣ f ∣₂
    pull f = cong ∣_∣₂ (sym (∘∙-assoc I.s E.β f)) ∙ cong (coHomFun∙ 55 f) reads
      ∙ SqRed⁺-natural 54 1 f ι ∙ cong (SqRed⁺ 54 1) (cong ∣_∣₂ (∘∙-idʳ f))

    input : ∣ x ∣₂ ≡ ∣ a ∘∙ p ∣₂ S.+ SqRed⁺ 48 3 ∣ r ∣₂
    input = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl)

    bottom : SqRed⁺ 51 1 ∣ a ∘∙ p ∣₂ ≡ 0ₕ∙ 52
    bottom = sym (SqRed⁺-natural 51 1 p ∣ a ∣₂)
      ∙ cong (coHomFun∙ 52 p) (Iso.inv ST.PathIdTrunc₀Iso TowerProbeIntegral.first)
      ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 52) refl)

abstract
  first : SqRed⁺ 51 1 ∣ x ∣₂ ≡ 0ₕ∙ 52
  first = cong (SqRed⁺ 51 1) input ∙ pres· (snd (SqRed⁺Hom {A = G} 51 1))
    ∣ a ∘∙ p ∣₂ (SqRed⁺ 48 3 ∣ r ∣₂)
    ∙ cong₂ F._+_ bottom (Q.first ∣ r ∣₂) ∙ F.+IdL _

Integral = Σ[ c ∈ (G →∙ I.Z) ] ∣ I.s ∘∙ c ∣₂ ≡ C.h

private
  l : G →∙ K 54
  l = Sq⁺∙ 52 2 ∘∙ (Sq⁺∙ 51 1 ∘∙ v)

  t : G →∙ K 54
  t = Sq⁺∙ 50 4 ∘∙ (Sq⁺∙ 48 2 ∘∙ r)

module Given (z : P →∙ I.Z) where
  right = Addition.sum (z ∘∙ p) (E.β ∘∙ t)
  integral = Addition.sum (E.β ∘∙ l) right

  abstract
    reads-right : I.s ∘∙ z ≡ b → ∣ I.s ∘∙ right ∣₂ ≡ SqRed⁺ 51 4 ∣ x ∣₂
    reads-right e = Addition.reads (z ∘∙ p) (E.β ∘∙ t) ∙ cong₂ R._+_
      (cong ∣_∣₂ (sym (∘∙-assoc I.s z p) ∙ cong (_∘∙ p) e ∙ ∘∙-assoc (Sq⁺∙ 51 4) a p))
      (pull t ∙ Q.fourth ∣ r ∣₂) ∙ sym (cong (SqRed⁺ 51 4) input
        ∙ pres· (snd (SqRed⁺Hom {A = G} 51 4)) ∣ a ∘∙ p ∣₂ (SqRed⁺ 48 3 ∣ r ∣₂))

    reads-integral : I.s ∘∙ z ≡ b → ∣ I.s ∘∙ integral ∣₂ ≡ C.h
    reads-integral e = Addition.reads (E.β ∘∙ l) right ∙ cong₂ R._+_ (pull l ∙ Q.third C.y) (reads-right e)

abstract
  exists : T.∥ Integral ∥₁
  exists = T.map (λ { (z , e) → Given.integral z , Given.reads-integral z e }) TowerProbeIntegral.integral
