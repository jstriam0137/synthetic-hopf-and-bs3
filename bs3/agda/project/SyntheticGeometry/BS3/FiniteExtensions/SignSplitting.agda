{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.FiniteExtensions.SignSplitting where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import Cubical.Algebra.AbGroup.Base using (AbGroup→Group)
open import SyntheticGeometry.BS3.LowerGeometry.CentralExtensionData
import SyntheticGeometry.BS3.FiniteExtensions.GroupCalculus as C
import SyntheticGeometry.BS3.FiniteExtensions.CentralWords as CW
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W
import SyntheticGeometry.BS3.FiniteExtensions.ExtensionCompare as EC
import SyntheticGeometry.BS3.FiniteExtensions.SectionWords as SW

module Extension {ℓE ℓA : Level} (e : ExtensionData BoolGroup ℓE ℓA)
  (u : total e .fst) (over : proj e .fst u ≡ false) where
  private
    G = total e
    A = AbGroup→Group (coeff e)
    q = proj e
    k = vert e
    module A = C.Operations A
    module B = GroupStr (BoolGroup .snd)
    module Compare = EC.Compare e
    module Weights = CW.Weights k
    module Weigh = Weights.Central (is-central e)
  open C.Operations G
  square-zero : q .fst (u · u) ≡ true
  square-zero = IsGroupHom.pres· (q .snd) u u ∙ cong₂ B._·_ over over
  defect : Σ[ v ∈ coeff e .fst ] k .fst v ≡ u · u
  defect = fiber-at-unit e (u · u) square-zero

  module Root (a : coeff e .fst) (square : A._·_ a a ≡ defect .fst) where
    corrected : G .fst
    corrected = k .fst (A.inv a) · u
    coefficient-zero : A._·_ (A._·_ (A.inv a) (A.inv a)) (defect .fst) ≡ A.1g
    coefficient-zero = cong₂ A._·_ (sym (A.invDistr a a)) (sym square) ∙ A.·InvL (A._·_ a a)
    involution : corrected · corrected ≡ 1g
    involution = Weigh.product refl refl
      ∙ cong (k .fst (A._·_ (A.inv a) (A.inv a)) ·_) (sym (defect .snd))
      ∙ sym (IsGroupHom.pres· (k .snd) (A._·_ (A.inv a) (A.inv a)) (defect .fst))
      ∙ cong (k .fst) coefficient-zero ∙ IsGroupHom.pres1 (k .snd)
    choose : Bool → G .fst
    choose true = 1g
    choose false = corrected
    multiplication : (a b : Bool) → choose (B._·_ a b) ≡ choose a · choose b
    multiplication true b = sym (·IdL (choose b))
    multiplication false true = sym (·IdR corrected)
    multiplication false false = sym involution
    hom : GroupHom BoolGroup G
    hom = choose , makeIsGroupHom multiplication
    projects : (b : Bool) → q .fst (hom .fst b) ≡ b
    projects true = IsGroupHom.pres1 (q .snd)
    projects false = Compare.shift-projects (A.inv a) u ∙ over
  split-if-square : (a : coeff e .fst) → A._·_ a a ≡ defect .fst
    → Σ[ h ∈ GroupHom BoolGroup G ] ((b : Bool) → q .fst (h .fst b) ≡ b)
  split-if-square a square = Root.hom a square , Root.projects a square

  square-if-split : (h : GroupHom BoolGroup G)
    → ((b : Bool) → q .fst (h .fst b) ≡ b)
    → ((a b : coeff e .fst) → k .fst a ≡ k .fst b → a ≡ b)
    → Σ[ a ∈ coeff e .fst ] A._·_ a a ≡ defect .fst
  square-if-split h right faithful = Values.first , sym
    (Values.coefficient faithful (W.square W.first) refl (defect .fst) (defect .snd))
    where
    module Values = SW.Read e h right false false u u over over
