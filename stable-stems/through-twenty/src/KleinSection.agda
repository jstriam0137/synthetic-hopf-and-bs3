{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KleinSection where

-- Split a short exact sequence by lifting two marked involutions
-- in the quotient to involutions upstairs, retaining the chosen axes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import StemSeven.TorsionTransfer using (Comm)
open import StemThree.CyclicPower using (module Generated)
open import ThreeByThree using (Period)
open import SevenSplit using (C₂; module Extend)
import SplitAxis
open IsGroupHom

Klein = DirProd C₂ C₂
e₁ e₂ : fst Klein
e₁ = fone , fzero
e₂ = fzero , fone

module Along {U V D : Group₀} (c : Comm V) (i : GroupHom U V) (H : GroupHom V D)
  (mono : isInjective i) (zero : (x : fst U) → isInKer H (fst i x))
  (lift : (x : fst V) → isInKer H x → isInIm i x)
  (chart : GroupEquiv Klein D)
  (x y : fst V) (xx : Period 2 V x) (yy : Period 2 V y)
  (a : fst H x ≡ fst (fst chart) e₁) (b : fst H y ≡ fst (fst chart) e₂) where
  private
    module A = GroupStr (snd V)
    module B = GroupStr (snd D)
    module X = Generated V x 1 xx
    module Y = Extend C₂ V X.hom c y yy
    q = compGroupHom Y.hom H

    abstract
      first : fst Y.hom e₁ ≡ x
      first = Y.first fone ∙ A.·IdR _

      on-bits : (i : fst Klein) → fst q i ≡ fst (fst chart) i
      on-bits ((0 , tt) , (0 , tt)) = pres1 (snd q) ∙ sym (pres1 (snd chart))
      on-bits ((1 , tt) , (0 , tt)) = cong (fst H) first ∙ a
      on-bits ((0 , tt) , (1 , tt)) = cong (fst H) Y.last ∙ b
      on-bits ((1 , tt) , (1 , tt)) = pres· (snd q) e₁ e₂ ∙ cong₂ B._·_
        (cong (fst H) first ∙ a)
        (cong (fst H) Y.last ∙ b)
        ∙ sym (pres· (snd chart) e₁ e₂)

  section = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv chart)) Y.hom
  abstract
    right : (u : fst D) → fst H (fst section u) ≡ u
    right u = on-bits (invEq (fst chart) u) ∙ secEq (fst chart) u

  module S = SplitAxis.At c i H section mono zero lift right idGroupEquiv chart
  equiv : GroupEquiv (DirProd U Klein) V
  equiv = S.chart
  open S public using (kernel; projects)

  private
    z = GroupStr.1g (snd U)
    abstract
      bits : (i : fst Klein) → fst (fst equiv) (z , i) ≡ fst Y.hom i
      bits j = cong₂ A._·_ (pres1 (snd i)) (cong (fst Y.hom) (retEq (fst chart) j)) ∙ A.·IdL _

  abstract
    first-axis : fst (fst equiv) (z , e₁) ≡ x
    first-axis = bits e₁ ∙ first

    second-axis : fst (fst equiv) (z , e₂) ≡ y
    second-axis = bits e₂ ∙ Y.last

-- Normalize a nonzero coset modulo the second axis. Only a
-- detector vanishing on that axis and one marked translation are needed.
module Normalize {D C R : Group₀} (chart : GroupEquiv Klein D)
  (test : GroupHom D C) (action : GroupHom R D) (t : fst R)
  (second : fst action t ≡ fst (fst chart) e₂)
  (killed : isInKer test (fst (fst chart) e₂)) where
  private
    module A = GroupStr (snd D)
    module B = GroupStr (snd R)
    target = fst (fst chart) e₁

  abstract
    adjust : (x : fst D) → ¬ isInKer test x →
      Σ[ u ∈ fst R ] (x A.· fst action u ≡ target)
    adjust x outside = choose (invEq (fst chart) x) (sym (secEq (fst chart) x))
      where
      choose : (i : fst Klein) → x ≡ fst (fst chart) i →
        Σ[ u ∈ fst R ] (x A.· fst action u ≡ target)
      choose ((0 , tt) , (0 , tt)) p = Empty.rec (outside
        (cong (fst test) (p ∙ pres1 (snd chart)) ∙ pres1 (snd test)))
      choose ((0 , tt) , (1 , tt)) p = Empty.rec (outside (cong (fst test) p ∙ killed))
      choose ((1 , tt) , (0 , tt)) p = B.1g , cong (x A.·_) (pres1 (snd action)) ∙ A.·IdR x ∙ p
      choose ((1 , tt) , (1 , tt)) p = t , cong₂ A._·_ p second
        ∙ sym (pres· (snd chart) ((1 , tt) , (1 , tt)) e₂)
