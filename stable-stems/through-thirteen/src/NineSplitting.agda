{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineSplitting where

-- The two-dimensional factor travels intact from S³ to the stable
-- stem. It can be split off without first choosing a Moore axes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; isPropIsEquiv; rCancelIsEquiv)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; GroupEquiv→GroupHom; compGroupHom; compGroupEquiv; GroupEquivDirProd; idGroupEquiv)
open import StableStems.Range using (module Stem)
open import MuClassification using (C₂; Candidate; exists; with-representative; module Charts)
open import NineGeometric using (A)
open import SixClassification using (P)
open import SevenFibre using (E₆)
open import SevenLiftDeath using (E₇; E₈)
import NextTargets as N
import FiveClassification as F
import SixClassification as S
import SevenClassification as L
import HopfCoordinates as H
import NineQuotient as Quotient
import NineKernel as Kernel
import TenImage
import SpectrumCharts

D = DirProd C₂ A
V = DirProd C₂ D

four : GroupEquiv D F.A₄
four = N.thirteen-four

five : GroupEquiv D F.A₅
five = compGroupEquiv four F.suspension

six : GroupEquiv D S.A₆
six = compGroupEquiv five S.suspension

seven : GroupEquiv (DirProd D C₂) L.A₇
seven = compGroupEquiv (GroupEquivDirProd six idGroupEquiv) L.splitting

eight : GroupEquiv (DirProd V C₂) H.A₈
eight = compGroupEquiv (H.associate C₂ D C₂)
  (compGroupEquiv (GroupEquivDirProd idGroupEquiv seven) N.seventeen-eight)

private
  module C = GroupStr (snd C₂)
  add-zero : GroupHom V (DirProd V C₂)
  fst add-zero v = v , C.1g
  snd add-zero = makeIsGroupHom (λ _ _ → ≡-× refl (sym (C.·IdR _)))

  to-nine : GroupHom V H.A₉
  to-nine = compGroupHom add-zero (compGroupHom (GroupEquiv→GroupHom eight) E₈)

  to-stable : GroupHom D (Stem.G 9 0)
  to-stable = compGroupHom (GroupEquiv→GroupHom six)
    (compGroupHom E₆ (compGroupHom E₇ (compGroupHom E₈ Kernel.stable)))

  opaque
    cancel : {X Y Z : Group₀} (f : GroupHom Y Z) (e : GroupEquiv X Y) (g : GroupEquiv X Z) →
      ((x : fst X) → fst (fst g) x ≡ fst f (fst (fst e) x)) → isEquiv (fst f)
    cancel f e g p = rCancelIsEquiv (fst f) (fst (fst e))
      (subst isEquiv (funExt p) (snd (fst g))) (snd (fst e))

  module Compare (c : Candidate) where
    low = fst (with-representative c)
    e : GroupEquiv P D
    e = GroupEquivDirProd idGroupEquiv (Charts.twelve-three low)
    e' : GroupEquiv H.V V
    e' = GroupEquivDirProd idGroupEquiv e

    opaque
      six-agrees : (v : fst P) → fst (fst (S.at-six c)) v ≡ fst (fst six) (fst (fst e) v)
      six-agrees (u , x) = cong (fst (fst S.suspension)) (cong (fst (fst F.suspension))
        (Charts.quaternionic low u x))

      nine-agrees : (v : fst H.V) → fst (fst (H.at-nine c)) v ≡ fst to-nine (fst (fst e') v)
      nine-agrees (u , v) = H.through c (u , v) ∙ cong
        (λ z → fst E₈ (fst (fst N.seventeen-eight) (u , fst (fst L.splitting) (z , C.1g))))
        (six-agrees v)

      agrees : (v : fst P) → fst (fst (Quotient.at-eleven c)) v ≡ fst to-stable (fst (fst e) v)
      agrees v = Quotient.survived c v ∙ cong (fst Kernel.stable) (H.from-six c v ∙
        cong (λ z → fst E₈ (fst E₇ (fst E₆ z))) (six-agrees v))

  opaque
    complete-nine : isEquiv (fst to-nine)
    complete-nine = T.rec (isPropIsEquiv _) (λ c → cancel to-nine (Compare.e' c)
      (H.at-nine c) (Compare.nine-agrees c)) exists

    complete : isEquiv (fst to-stable)
    complete = T.rec (isPropIsEquiv _) (λ c → cancel to-stable (Compare.e c)
      (Quotient.at-eleven c) (Compare.agrees c)) exists

nine : GroupEquiv V H.A₉
nine = (fst to-nine , complete-nine) , snd to-nine

stable : GroupEquiv D (Stem.G 9 0)
stable = (fst to-stable , complete) , snd to-stable

ten : GroupEquiv (DirProd ℤGroup D) TenImage.A
ten = compGroupEquiv (GroupEquivDirProd idGroupEquiv stable) TenImage.Oriented.equivalence

ninth-stem : (k : ℕ) → GroupEquiv D (Stem.G 9 k)
ninth-stem k = compGroupEquiv stable (Stem.stabilize 9 k)

spectrum : (k : ℕ) → GroupEquiv D (SpectrumCharts.G 9 k)
spectrum k = compGroupEquiv stable (SpectrumCharts.from-base 9 k)

-- Any second element outside the distinguished line gives compatible
-- ordinary elementary-abelian coordinates, including the two product marks.
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import NineGeometricKernel using (b; survives; twice)
open import NineJamesCases using (charts)
open import MuClassification using (K; SplitCharts)
open import SplitKernel using (a₁; a₂; a₃)
open import NineProducts using (by-η)
open import UnstableClient using (module Q; thirteen-seven)
open import SuspensionComposition using (iterate)
import NineJamesFour as Four
import NinthStem
import NineClassification as B
import EighthClassification as Eight

private
  module A₃ = GroupStr (snd A)
  module A₄ = GroupStr (snd F.A₄)
  module Y = GroupStr (snd (Stem.G 9 0))
  open IsGroupHom
  u v : fst K
  u = (1 , tt) , (0 , tt)
  v = (0 , tt) , (1 , tt)
  E = suspMapπ'Hom {A = S₊∙ 3} 11

  abstract
    exponent : (x : fst A) → pos 2 ℤ[ A ]· x ≡ 1π' 12
    exponent x = T.rec (A₃.is-set _ _) (λ c → let t = fst (with-representative c) in
      Four.Mark.exponent A b (Charts.twelve-three t , Charts.mark t) x) exists

    bottom : (x : fst A) → fst (fst four) (C.1g , x) ≡ fst E x
    bottom x = Q.formula 11 (fst (fst thirteen-seven) C.1g) x
      ∙ cong (A₄._· fst E x)
        (cong (fst (Q.post 11)) (pres1 (snd thirteen-seven)) ∙ pres1 (snd (Q.post 11)))
      ∙ A₄.·IdL _

module With (x : fst A) (nz : ¬ (x ≡ 1π' 12)) (other : ¬ (x ≡ b)) where
  private
    module Pair = Four.Mark.With.Binary A b (π'-comm 10 {A = S₊∙ 3})
      NinthStem.upper survives twice x nz other (exponent x)

  low : SplitCharts
  low = charts {C = K} u (fst Pair.equivalence) (snd Pair.equivalence)

  open Charts low public using (twelve-two; twelve-three; thirteen-four)

  marked : fst (fst twelve-three) v ≡ x
  marked = Pair.on-lift

  axes : GroupEquiv P D
  axes = GroupEquivDirProd idGroupEquiv twelve-three

  fourteen-five = compGroupEquiv axes five
  fifteen-six = compGroupEquiv axes six
  sixteen-seven = compGroupEquiv (GroupEquivDirProd axes idGroupEquiv) seven
  seventeen-eight = compGroupEquiv (GroupEquivDirProd (GroupEquivDirProd idGroupEquiv axes) idGroupEquiv) eight
  eighteen-nine = compGroupEquiv (GroupEquivDirProd idGroupEquiv axes) nine

  basis : GroupEquiv P (Stem.G 9 0)
  basis = compGroupEquiv B.Shear.change (compGroupEquiv axes stable)
  nineteen-ten = compGroupEquiv (GroupEquivDirProd idGroupEquiv basis) TenImage.Oriented.equivalence

  at : (k : ℕ) → GroupEquiv P (Stem.G 9 k)
  at k = compGroupEquiv basis (Stem.stabilize 9 k)
  section : (k : ℕ) → GroupEquiv P (SpectrumCharts.G 9 k)
  section k = compGroupEquiv basis (SpectrumCharts.from-base 9 k)

  private
    abstract
      compare : (c : Candidate) (a : fst P) →
        fst (fst axes) (B.Shear.shear a) ≡ fst (fst (Compare.e c)) (B.Shear.shear a) →
        fst (fst basis) a ≡ fst (fst (B.Basis.stable c)) a
      compare c a p = cong (fst (fst stable)) p ∙ sym (Compare.agrees c (B.Shear.shear a))

  abstract
    first : fst (fst basis) a₁ ≡ fst by-η Eight.ν̄
    first = T.rec (Y.is-set _ _) (λ c → compare c a₁ (≡-× refl
      (pres1 (snd twelve-three) ∙ sym (pres1 (snd (Charts.twelve-three (fst (with-representative c)))))))
      ∙ B.Basis.first c) exists

    second : fst (fst basis) a₂ ≡ fst by-η Eight.ση
    second = T.rec (Y.is-set _ _) (λ c → compare c a₂ (≡-× refl
      (Charts.mark low ∙ sym (Charts.mark (fst (with-representative c))))) ∙ B.Basis.second c) exists

    third : fst (fst basis) a₃ ≡ fst (iterate 11 2 8) x
    third = cong (fst (iterate 12 3 7)) (bottom _ ∙ cong (fst E) marked)
