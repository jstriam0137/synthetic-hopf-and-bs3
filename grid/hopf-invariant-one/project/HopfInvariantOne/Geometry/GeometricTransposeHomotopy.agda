{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricTransposeHomotopy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Rows
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.FiniteFullDualSecondPage as Dual
import HopfInvariantOne.Geometry.ReducedModTwoExponent as F₂

module At {X : Pointed₀} {A B C : EMCoordinates} (f : Observations X A)
  (g : Observations (Stage.next f) B) (j : Observations (Stage.next g) C) (n : ℕ) where
  private
    module R = Full.Layer f (2 + n) using (Q; Coverage; module F)
    module S = Full.Layer g (suc n) using (Q; Coverage; module F)
    module T = Full.Layer j n using (Q; Coverage; module F)
    R₀ R₁ R₂ : AbGroup ℓ-zero
    R₀ = coHomRedGr (5 + n) ℤ/2 R.Q
    R₁ = coHomRedGr (4 + n) ℤ/2 S.Q
    R₂ = coHomRedGr (3 + n) ℤ/2 T.Q
    module E = AbGroupStr (R₁ .snd)
    module M = AbGroupStr (S.F.G .snd)
    module K = AbGroupStr (ℤ/2 .snd)
    d : AbGroupHom R₁ R₀
    d = Rows.Differential.differential (Stage.projection g) (Stage.projection f) ℤ/2 (4 + n)
    e : AbGroupHom R₂ R₁
    e = Rows.Differential.differential (Stage.projection j) (Stage.projection g) ℤ/2 (3 + n)
  module From (a : R.Coverage) (b : S.Coverage) (c : T.Coverage) where
    private
      module D = Dual.Pair.In f g (suc n) a b using (differential; on-class)
      module Q = Dual.Pair.In g j n b c using (differential; on-class)
    module With (h : AbGroupHom R₀ R₁) (k : AbGroupHom R₁ R₂) (v : AbGroupHom R₁ R₁)
      (law : (x : R₁ .fst) → e .fst (k .fst x) E.+ h .fst (d .fst x) ≡ v .fst x E.+ x)
      (back : AbGroupHom S.F.G R.F.G) (next : AbGroupHom T.F.G S.F.G) (dual-v : S.F.G .fst → S.F.G .fst)
      (on-h : (α : S.F.G .fst) (y : R₀ .fst) → back .fst α .fst .fst y ≡ α .fst .fst (h .fst y))
      (on-k : (α : T.F.G .fst) (x : R₁ .fst) → next .fst α .fst .fst x ≡ α .fst .fst (k .fst x))
      (on-v : (α : S.F.G .fst) (x : R₁ .fst) → dual-v α .fst .fst x ≡ α .fst .fst (v .fst x)) where
      abstract
        square : (α : S.F.G .fst) → D.differential .fst (back .fst α) M.+ next .fst (Q.differential .fst α) ≡ dual-v α M.+ α
        square α = S.F.equal _ _ λ x → cong₂ K._+_ (D.on-class (back .fst α) x ∙ on-h α (d .fst x))
          (on-k (Q.differential .fst α) x ∙ Q.on-class α (k .fst x))
          ∙ K.+Comm _ _ ∙ sym (IsGroupHom.pres· (α .fst .snd) (e .fst (k .fst x)) (h .fst (d .fst x)))
          ∙ cong (α .fst .fst) (law x) ∙ IsGroupHom.pres· (α .fst .snd) (v .fst x) x
          ∙ cong (K._+ (α .fst .fst x)) (sym (on-v α x))
