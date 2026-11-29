{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.FiniteExtensions.BinarySplitting where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import Cubical.Algebra.AbGroup.Base using (AbGroup→Group)
open import SyntheticGeometry.BS3.LowerGeometry.CentralExtensionData
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.BinaryTriangleDetection as Detect
import SyntheticGeometry.BS3.FiniteExtensions.GroupCalculus as C
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W
import SyntheticGeometry.BS3.FiniteExtensions.LatticeCoefficients as L
import SyntheticGeometry.BS3.FiniteExtensions.BinaryCorrections as BC
import SyntheticGeometry.BS3.FiniteExtensions.ExtensionCompare as EC

module Extension {ℓE ℓA : Level} (ext : ExtensionData B.binary-octahedral-group ℓE ℓA)
  (a c : total ext .fst) (qa : proj ext .fst a ≡ B.a) (qc : proj ext .fst c ≡ B.c) where
  private
    G = total ext
    A = coeff ext
    q = proj ext
    k = vert ext
    module A = C.Operations (AbGroup→Group A)
    module Coefficients = L.Evaluate A
    module Compare = EC.Compare ext
  open C.Operations G
  z p : G .fst
  z = (a · a) · (a · a)
  p = a · c
  d-word e-word f-word : W.Word
  d-word = W.product (W.square W.second) W.second
  e-word = W.binary
  f-word = W.square (W.fourth W.first)

  d-zero : q .fst ((c · c) · c) ≡ B.identity
  d-zero = W.natural q a c d-word ∙ cong₂ (λ x y → W.value B.binary-octahedral-group x y d-word) qa qc
  e-zero : q .fst ((p · p) · inv z) ≡ B.identity
  e-zero = W.natural q a c e-word ∙ cong₂ (λ x y → W.value B.binary-octahedral-group x y e-word) qa qc
  f-zero : q .fst (z · z) ≡ B.identity
  f-zero = W.natural q a c f-word ∙ cong₂ (λ x y → W.value B.binary-octahedral-group x y f-word) qa qc

  first-defect : Σ[ v ∈ A .fst ] k .fst v ≡ (c · c) · c
  first-defect = fiber-at-unit ext _ d-zero
  second-defect : Σ[ v ∈ A .fst ] k .fst v ≡ (p · p) · inv z
  second-defect = fiber-at-unit ext _ e-zero
  third-defect : Σ[ v ∈ A .fst ] k .fst v ≡ z · z
  third-defect = fiber-at-unit ext _ f-zero
  obstruction : A .fst
  obstruction = second-defect .fst
  ac-defect : p · p ≡ k .fst obstruction · z
  ac-defect = recover-right (p · p) z (k .fst obstruction) (sym (second-defect .snd))

  za : z · a ≡ a · z
  za = cong (_· a) (sym (power-four a)) ∙ sym (power-step-right a 4) ∙ cong (a ·_) (power-four a)
  z-as-p : z ≡ inv (k .fst obstruction) · (p · p)
  z-as-p = sym (cancel-head (k .fst obstruction) z)
    ∙ cong (inv (k .fst obstruction) ·_) (sym ac-defect)
  zp : z · p ≡ p · z
  zp = cong (_· p) z-as-p
    ∙ sym (commutes-product p (inv (k .fst obstruction)) (p · p)
      (commutes-inverse p (k .fst obstruction) (sym (is-central ext obstruction p)))
      (commutes-product p p p refl refl))
    ∙ cong (p ·_) (sym z-as-p)
  zc : z · c ≡ c · z
  zc = cong (z ·_) (sym (cancel-head a c))
    ∙ commutes-product z (inv a) p (commutes-inverse z a za) zp
    ∙ cong (_· z) (cancel-head a c)

  module Half (v : A .fst) (half : A._·_ v v ≡ obstruction) where
    private
      d = first-defect .fst
      e = second-defect .fst
      f = third-defect .fst
      eval = Coefficients.four d e f v
      lattice = compGroupHom eval k
      central : (w : L.Four .fst) (g : G .fst)
        → lattice .fst w · g ≡ g · lattice .fst w
      central w = is-central ext (eval .fst w)
      c3 : (c · c) · c ≡ lattice .fst BC.d
      c3 = sym (first-defect .snd) ∙ cong (k .fst) (sym (Coefficients.four-first d e f v))
      ac2 : p · p ≡ lattice .fst BC.e · z
      ac2 = ac-defect ∙ cong (λ w → k .fst w · z) (sym (Coefficients.four-second d e f v))
      zz : z · z ≡ lattice .fst BC.f
      zz = sym (third-defect .snd) ∙ cong (k .fst) (sym (Coefficients.four-third d e f v))
      half-zero : lattice .fst BC.sigma ≡ 1g
      half-zero = cong (k .fst) (Coefficients.four-half d e f v half) ∙ IsGroupHom.pres1 (k .snd)
      module Corrected = BC.Correction lattice central a c z refl c3 ac2 zz za zc half-zero
        using (hom; turn-readback; cycle-readback)
    abstract
      hom : GroupHom B.binary-octahedral-group G
      hom = Corrected.hom
      turn-projects : q .fst (hom .fst B.a) ≡ B.a
      turn-projects = cong (q .fst) Corrected.turn-readback
        ∙ Compare.shift-projects (eval .fst BC.s) a ∙ qa
      cycle-projects : q .fst (hom .fst B.c) ≡ B.c
      cycle-projects = cong (q .fst) Corrected.cycle-readback
        ∙ Compare.shift-projects (eval .fst BC.t) c ∙ qc
      projects : (g : B.Form) → q .fst (hom .fst g) ≡ g
      projects = Detect.homs-on-generators (compGroupHom hom q) idGroupHom turn-projects cycle-projects
  split-if-half : (v : A .fst) → A._·_ v v ≡ obstruction
    → Σ[ h ∈ GroupHom B.binary-octahedral-group G ] ((g : B.Form) → q .fst (h .fst g) ≡ g)
  split-if-half v half = Half.hom v half , Half.projects v half
