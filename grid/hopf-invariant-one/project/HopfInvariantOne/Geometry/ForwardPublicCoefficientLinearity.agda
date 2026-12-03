{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ForwardPublicCoefficientLinearity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm; +-zero; +-assoc; isSetℕ)
open import Cubical.Data.Nat.Order using (_<_; _≤_; isProp≤; ≤-trans; ≤SumRight; ≤SumLeft; suc-≤-suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.NativeGradedBarEvaluation as Bar
import HopfInvariantOne.Geometry.FreeBarGradedCoefficientAction as Graded
import HopfInvariantOne.Geometry.StableCoefficientBasisTest as Words
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.StableReducedOperationUnit as Unit
import HopfInvariantOne.Geometry.FreeBarCoefficientAction as Native
import HopfInvariantOne.Geometry.FreeBarAllCoefficientLinearity as Old
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.BoundedGeometricCoefficientEvaluation as Geometric
import HopfInvariantOne.Algebra.BoundedRowRegrading as Change

module At (range : G.Cutoffs) (s k w : ℕ) (ample : w ≤ k) (Z : Pointed₀) where
  private
    module B = Bar.At range s using (Y; V; tag; cast; extract; positive; eval; module In)
    module Y = Geometric.At Z k w ample using (Actual; module G; module In; unit)
    module E = Ext.At range s k w ample Z using (Values; module In)
  module By (v : E.Values) where
    map : (t : ℕ) → t ≤ w → AbGroupHom (B.Y t) (Y.G.H t)
    map = E.In.extension v
    private module C = Change.At B.Y Y.G.H w map using (natural)
    module On (g : ℕ) (b : g ≤ w) (z : B.V g) where
      private
        V : ℕ → Type₀
        V i = Y.G.H i .fst
        x = map g b .fst z
        unit-case : (ok : g + 0 ≤ w) → map (g + 0) ok .fst (B.eval g 0 z .fst Unit.unit) ≡ Y.G.In.act g 0 ok Unit.unit .fst x
        unit-case ok = cong (map (g + 0) ok .fst) (Graded.At.In.named range s g 0 z Unit.unitWord)
          ∙ C.natural (sym p) b ok z ∙ cong (subst V (sym p)) (sym (Y.unit g ok x)) ∙ cancel (Y.G.In.act g 0 ok Unit.unit .fst x)
          where
          p = +-zero g
          cancel : (y : V (g + 0)) → subst V (sym p) (subst V p y) ≡ y
          cancel y = sym (substComposite V p (sym p) y) ∙ cong (λ q → subst V q y) (isSetℕ _ _ _ refl) ∙ substRefl y
        zero-case : (ok : g + 0 ≤ w) (a : Op.Operations 0 .fst) → map (g + 0) ok .fst (B.eval g 0 z .fst a) ≡ Y.G.In.act g 0 ok a .fst x
        zero-case ok a = Words.At.complete 0 (Y.G.H (g + 0)) l r tests a ∙ Y.In.computes g 0 ok x a
          where
          l = compGroupHom (B.eval g 0 z) (map (g + 0) ok)
          r = Y.In.eval g 0 ok x
          tests = λ θ → subst (λ c → l .fst c ≡ r .fst c) (sym (cong (Words.word 0) (Words.unit-word θ)))
            (unit-case ok ∙ sym (Y.In.computes g 0 ok x Unit.unit))
        pos : (a : ℕ) (ok : g + suc a ≤ w) (α : Op.Operations (suc a) .fst) →
          map (g + suc a) ok .fst (B.eval g (suc a) z .fst α) ≡ Y.G.In.act g (suc a) ok α .fst x
        pos a ok α = cong (map (g + e) ok .fst) (B.extract (B.positive g a α z ∙ B.cast p nz))
          ∙ C.natural p l ok nz
          ∙ cong (subst V p) (Old.At.In.On.linear range s k w ample Z v a g l z α)
          ∙ sym (substComposite (λ n → Y.Actual n .fst) shift (cong (k +_) p) u)
          ∙ cong₂ (λ path y → subst (λ n → Y.Actual n .fst) path y)
              (isSetℕ _ _ (shift ∙ cong (k +_) p) (sym (+-assoc k g e)))
              (cong₂ (λ h y → Act.At.On.action (k + g) e h α Z .fst y) (isProp≤ small (Y.G.small g e ok))
                (cong (λ h → map g h .fst z) (isProp≤ fits b)))
          where
          e = suc a
          p = +-comm e g
          l : e + g ≤ w
          l = subst (_≤ w) (sym p) ok
          nz = Native.At.acts-on range a g s z .fst α
          fits : g ≤ w
          fits = ≤-trans ≤SumRight l
          small : e < suc (k + g)
          small = suc-≤-suc (≤-trans ≤SumLeft (≤-trans l (≤-trans ample ≤SumLeft)))
          shift : (k + g) + e ≡ k + (e + g)
          shift = sym (+-assoc k g e) ∙ cong (k +_) (+-comm g e)
          u = Act.At.On.action (k + g) e small α Z .fst (map g fits .fst z)
      abstract
        linear : (e : ℕ) (ok : g + e ≤ w) (a : Op.Operations e .fst) →
          map (g + e) ok .fst (B.eval g e z .fst a) ≡ Y.G.In.act g e ok a .fst x
        linear zero = zero-case
        linear (suc a) = pos a
