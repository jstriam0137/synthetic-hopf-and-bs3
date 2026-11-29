{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.FiniteExtensions.SplitLiftResidues where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Algebra.AbGroup.Base
open import SyntheticGeometry.BS3.LowerGeometry.CentralExtensionData
import SyntheticGeometry.BS3.Octahedral.Subgroups as S
import SyntheticGeometry.BS3.FiniteExtensions.GroupCalculus as C
import SyntheticGeometry.BS3.FiniteExtensions.CentralWords as CW
import SyntheticGeometry.BS3.FiniteExtensions.SectionWords as SW
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W
import SyntheticGeometry.BS3.FiniteExtensions.DicyclicPresentation as P
import SyntheticGeometry.BS3.FiniteExtensions.DicyclicRelators as Relators
import SyntheticGeometry.BS3.FiniteExtensions.DicyclicSplitting as DS

module Quaternion {ℓE ℓA : Level} (e : ExtensionData S.Q16 ℓE ℓA)
  (x y : total e .fst) (px : proj e .fst x ≡ P.axial) (py : proj e .fst y ≡ P.edge-q)
  (h : GroupHom S.Q16 (total e)) (right : (g : S.Q16 .fst) → proj e .fst (h .fst g) ≡ g)
  (faithful : (a b : coeff e .fst) → vert e .fst a ≡ vert e .fst b → a ≡ b) where
  private
    A = AbGroup→Group (coeff e)
    module Abelian = AbGroupStr (coeff e .snd)
    module Values = SW.Read e h right P.axial P.edge-q x y px py
      using (first; second; coefficient)
    module Defect = DS.Quaternion e x y px py using (reverse-defect; half-defect)
    identity : GroupHom A A
    identity = idGroupHom
    module Weight = CW.Weights identity
    module Weigh = Weight.Central Abelian.+Comm
  open C.Operations A
  s t : coeff e .fst
  s = Values.first
  t = Values.second
  reverse-simplifies : W.value A s t W.axial-conjugate ≡ s · s
  reverse-simplifies = cong (_· s) (fixed-conjugate t s (Abelian.+Comm t s))
  reverse-square : s · s ≡ Defect.reverse-defect .fst
  reverse-square = sym reverse-simplifies
    ∙ sym (Values.coefficient faithful W.axial-conjugate Relators.Quaternion.reverse
      (Defect.reverse-defect .fst) (Defect.reverse-defect .snd))

  half-root : coeff e .fst
  half-root = t · inv (s · s)
  half-simplifies : half-root · half-root ≡ W.value A s t W.axial-fourth
  half-simplifies = Weigh.product {u = t} {v = t} {a = inv (s · s)} {b = inv (s · s)} refl refl
    ∙ cong ((t · t) ·_) (sym (invDistr (s · s) (s · s)))
  half-square : half-root · half-root ≡ Defect.half-defect .fst
  half-square = half-simplifies
    ∙ sym (Values.coefficient faithful W.axial-fourth Relators.Quaternion.half
      (Defect.half-defect .fst) (Defect.half-defect .snd))

  even-defects : Σ[ a ∈ coeff e .fst ] Σ[ b ∈ coeff e .fst ]
    ((a · a ≡ Defect.reverse-defect .fst) × (b · b ≡ Defect.half-defect .fst))
  even-defects = s , half-root , reverse-square , half-square
