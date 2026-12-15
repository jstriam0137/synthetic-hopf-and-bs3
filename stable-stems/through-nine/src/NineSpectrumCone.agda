{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineSpectrumCone where

-- The adjoint of a ninth-stem class is a map S¹⁹ → ΩS¹¹.
-- Restrict it along the collapse Cη₁₇ → S¹⁹. This kills precisely
-- the products with η. Its image is the kernel on the bottom cell.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; IsGroupHom; isInIm; isInKer; Ker)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; compGroupHom; compGroupEquiv; invGroupEquiv; idGroupHom)
open import Cubical.Algebra.Group.Exact using (IsExact; im∈ker; ker∈im)
open import StableStems.Range using (module Stem)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; source-bound; image-via)
import StemThree.GroupImageBound as Finite
open import SpectrumCharts using (G; from-base)
open SpectrumCharts.Products using (image)
open import SpectrumPairings using (read; read-class)
open import NineSpectrum using (η; module EtaRight; ν³; σ·η²; ν̄; σ·η; ν̄·η; ση·η)
open import NineSpectrumImage public
import EighthClassification as Eight
import LowProducts as P
import StemSeven.EtaPre as Pre
import Puppe

private
  module L = Puppe.Loops (S₊∙ 11)
  module S = Puppe.Spheres (S₊∙ 10)
  module C = L.Sequence (P.η 14)
  X = G 8 1
  Z = G 9 0
  W = L.H C.C.Cofiber

  before : GroupEquiv X (L.H (S₊∙ 18))
  before = compGroupEquiv (read 8 1 1) (S.sphere 17)

  adjoint : GroupEquiv Z (L.H (S₊∙ 19))
  adjoint = compGroupEquiv (invGroupEquiv (from-base 9 0)) (S.sphere 18)

  a = fst adjoint
  b = fst before
  e₈ = fst (from-base 8 1)
  abstract
    natural : (x : fst X) →
      fst C.suspended (fst (fst before) x) ≡ fst (fst adjoint) (fst multiply x)
    natural x = sym (cong (λ y → fst C.suspended (fst (fst before) y)) (secEq e₈ x))
      ∙ on-sphere (invEq e₈ x)
      ∙ cong (λ y → fst (fst adjoint) (fst multiply y)) (secEq e₈ x)
      where
      on-sphere : (y : fst (Stem.G 8 0)) →
        fst C.suspended (fst (fst before) (image 8 1 y)) ≡
          fst (fst adjoint) (fst multiply (image 8 1 y))
      on-sphere = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
          cong (λ z → fst C.suspended (fst (fst (S.sphere 17)) z)) (read-class 8 1 1 f)
        ∙ cong (λ g → fst (L.pull g) (fst (fst (S.sphere 17)) ∣ Stem.suspend 8 f 1 ∣₂))
            (Pre.With.to-normal (P.η 14))
        ∙ S.natural 18 17 (P.η 15) (Stem.suspend 8 f 1)
        ∙ cong (fst (fst (S.sphere 18)))
            (cong ∣_∣₂ (cong (Stem.suspend 8 f 1 ∘∙_) (Pre.With.to-normal (P.η 15)))
              ∙ sym (retEq (fst (from-base 9 0)) ∣ Stem.suspend 8 f 1 ∘∙ P.η 16 ∣₂))
        ∙ cong (fst (fst adjoint))
            (sym (EtaRight.evaluate (image 8 1 ∣ f ∣₂) η (Stem.suspend 8 f 1) (P.η 15)
              (read-class 8 1 1 f) (read-class 1 8 15 (P.η 0))))

test : GroupHom Z W
test = compGroupHom (GroupEquiv→GroupHom adjoint) C.collapse

bottom : GroupHom W (L.H (S₊∙ 17))
bottom = C.restrict

abstract
  at-nine : IsExact multiply test
  im∈ker (at-nine x) = PT.rec (GroupStr.is-set (snd W) _ _)
    λ { (y , p) → im∈ker (C.at-top (fst (fst adjoint) x))
      PT.∣ fst (fst before) y , natural y ∙ cong (fst (fst adjoint)) p ∣₁ }
  ker∈im (at-nine x) p = PT.map (λ { (v , q) → invEq b v ,
    sym (retEq a _) ∙ cong (invEq a)
      (sym (natural (invEq b v)) ∙ cong (fst C.suspended) (secEq b v) ∙ q) ∙ retEq a x })
    (ker∈im (C.at-top (fst a x)) p)

  at-cone : IsExact test bottom
  im∈ker (at-cone w) p = im∈ker (C.at-cone w)
    (PT.map (λ { (x , q) → fst (fst adjoint) x , q }) p)
  ker∈im (at-cone w) p = PT.map (λ { (x , q) → invEq (fst adjoint) x ,
    cong (fst C.collapse) (secEq (fst adjoint) x) ∙ q }) (ker∈im (C.at-cone w) p)

  vanishes : (x : fst Z) → Factors x → isInKer test x
  vanishes x p = im∈ker (at-nine x) PT.∣ p ∣₁

  detects : (x : fst Z) → ¬ isInKer test x → ¬ Factors x
  detects x nz p = nz (vanishes x p)

  cube : isInKer test ν³
  cube = vanishes ν³ (ν̄ , ν̄·η)

  composite : isInKer test σ·η²
  composite = vanishes σ·η² (σ·η , ση·η)

private
  code : Iso (fst Eight.Klein) (Fin 4)
  code = Iso-Fin×Fin-Fin· {2} {2}
  e = fst (Eight.spectrum 1)
  underlying : Ker bottom → fst W
  underlying = fst

  abstract
    small : Bound 4 (fst X)
    small _ f = PT.∣ (λ i → Iso.fun code (invEq e (f i))) , (λ i j p →
      sym (secEq e (f i)) ∙ cong (fst e)
        (sym (Iso.ret code (invEq e (f i))) ∙ cong (Iso.inv code) p ∙ Iso.ret code (invEq e (f j)))
        ∙ secEq e (f j)) ∣₁

abstract
  products : ImageBound 4 (fst multiply)
  products = source-bound (fst multiply) small

  kernel : Bound 4 (Ker test)
  kernel n f = PT.map (λ { (label , same) → label , λ i j p →
    Σ≡Prop (λ _ → GroupStr.is-set (snd W) _ _) (same i j p) })
    (Finite.kernel-bound (idGroupHom {G = Z}) test (fst multiply)
      (λ x → ker∈im (at-nine x)) products n f)

  -- It now suffices to show there are at most two values on the cone.
  from-image : ImageBound 2 (fst test) → Bound 8 (fst Z)
  from-image h = Finite.extension-from-lift (idGroupHom {G = Z}) test {m = 2} {n = 4}
    (fst multiply) h (λ x → ker∈im (at-nine x)) products

  from-cone : Bound 2 (Ker bottom) → Bound 8 (fst Z)
  from-cone h = from-image (image-via (fst test) underlying
    (λ x → PT.∣ (fst test x , im∈ker (at-cone _) PT.∣ x , refl ∣₁) , refl ∣₁)
    (source-bound underlying h))
