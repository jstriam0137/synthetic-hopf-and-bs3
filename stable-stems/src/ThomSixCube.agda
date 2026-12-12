{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThomSixCube where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Int.Base using (abs; ℤ; pos)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; _ℤ[_]·_; rUnitℤ·ℤ)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
import Cubical.HITs.SetTruncation as ST
open import ProjectiveThom using (module CP)
open import ThomSixDegree using (module A; coordinate; magnitude)
import TensorCoordinates as Co
open Co using (cube; cube₃; cube₇)
import TorusEulerSquare as Euler
open import DiagonalTorus using (T)

private
  opaque
    coordinate₃ : GroupEquiv (coHomGr 6 (CP.HP 3)) ℤGroup
    coordinate₃ = Co.coordinate₃
    coordinate₇ : GroupEquiv (coHomGr 6 (CP.HP 7)) ℤGroup
    coordinate₇ = Co.coordinate₇
    coordinate₃-one : coordinate₃ .fst .fst cube₃ ≡ pos 1
    coordinate₃-one = Co.coordinate₃-one
    coordinate₇-one : coordinate₇ .fst .fst cube₇ ≡ pos 1
    coordinate₇-one = Co.coordinate₇-one
    link : coordinate₃ ≡ Co.coordinate₃
    link = refl

  K = coHomGr 6 (CP.HP 7)
  R = coHomMorph 6 (A.above 4)

  restrict : (c : coHom 2 T) →
    R .fst (cube (coHomFun 2 (CP.classifier 7) c)) ≡ cube (coHomFun 2 (CP.classifier 3) c)
  restrict = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

  abstract
    generic : (G H : Group₀) (a : GroupEquiv G ℤGroup) (b : GroupEquiv H ℤGroup)
      (p : GroupHom G H) (u : fst G) → a .fst .fst u ≡ pos 1 → b .fst .fst (p .fst u) ≡ pos 1 →
      (v : fst G) → v ≡ (b .fst .fst (p .fst v)) ℤ[ G ]· u
    generic G H a b p u start end v = first ∙ cong (_ℤ[ G ]· u) (sym readback)
      where
      m : ℤ
      m = a .fst .fst v
      first : v ≡ m ℤ[ G ]· u
      first = isoFunInjective (equivToIso (fst a)) _ _
        (sym (homPresℤ· (GroupEquiv→GroupHom a) u m
          ∙ cong (m ℤ[ ℤGroup ]·_) start ∙ rUnitℤ·ℤ m))
      readback : b .fst .fst (p .fst v) ≡ m
      readback = cong (λ z → b .fst .fst (p .fst z)) first
        ∙ homPresℤ· (compGroupHom p (GroupEquiv→GroupHom b)) u m
        ∙ cong (m ℤ[ ℤGroup ]·_) end ∙ rUnitℤ·ℤ m

    coefficient : (v : fst K) → v ≡ (coordinate₃ .fst .fst (R .fst v)) ℤ[ K ]· cube₇
    coefficient = generic K (coHomGr 6 (CP.HP 3)) coordinate₇ coordinate₃ R cube₇
      coordinate₇-one (cong (coordinate₃ .fst .fst) (restrict Euler.c) ∙ coordinate₃-one)

module Read {Y : Pointed₀} (r : typ Y → coHomK 6) (f : A.Family Y) where
  open A.Evaluate f public using (extend; first)
  class : fst K
  class = ST.∣ (λ z → r (extend z)) ∣₂
  index : ℤ
  index = coordinate₃ .fst .fst (R .fst class)
  fibre-degree : ℤ
  fibre-degree = coordinate .fst .fst ST.∣ (λ z → r (fst first z)) ∣₂

  abstract
    cube-law : class ≡ index ℤ[ K ]· cube₇
    cube-law = coefficient class

    size : abs index ≡ abs fibre-degree
    size = cong (λ v → abs (coordinate₃ .fst .fst v))
      (cong ST.∣_∣₂ (funExt λ z → cong r (A.Evaluate.bottom f z)))
      ∙ cong (λ g → abs (g .fst .fst (coHomFun 6 A.collapse ST.∣ (λ z → r (fst first z)) ∣₂))) link
      ∙ sym (magnitude ST.∣ (λ z → r (fst first z)) ∣₂)
