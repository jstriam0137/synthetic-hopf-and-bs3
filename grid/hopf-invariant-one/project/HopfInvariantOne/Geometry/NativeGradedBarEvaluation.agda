{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.NativeGradedBarEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-comm; isSetℕ)
open import Cubical.Data.Sigma using (Σ-syntax; ΣPathP)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.GradedAbelianTransport as Grade
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FreeBarPositiveOperationChain as P
import HopfInvariantOne.Geometry.FreeBarCoefficientAction as C
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as F
import HopfInvariantOne.Geometry.FreeBarGradedCoefficientAction as E
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Op
import HopfInvariantOne.Geometry.StableReducedOperationUnit as Unit
import HopfInvariantOne.Geometry.StableCoefficientBasisTest as Words

module At (range : G.Cutoffs) (s : ℕ) where
  Y = F.Bar.Y range s
  V : ℕ → Type₀
  V g = Y g .fst
  A : ℕ → Type₀
  A e = Op.At.Free e .fst
  Total = Σ ℕ V
  tag : (g : ℕ) → V g → Total
  tag g z = g , z
  cast : {g h : ℕ} (p : g ≡ h) (z : V g) → tag g z ≡ tag h (subst V p z)
  cast p z = ΣPathP (p , subst-filler V p z)
  extract : {g : ℕ} {x y : V g} → tag g x ≡ tag g y → x ≡ y
  extract {g} {x} {y} p = subst (λ q → PathP (λ i → V (q i)) x y) (isSetℕ g g (cong fst p) refl) (λ i → p i .snd)
  eval : (g e : ℕ) (z : V g) → AbGroupHom (Op.At.Free e) (Y (g + e))
  eval g e = E.At.In.eval range s g e
  apply : (e : ℕ) → A e → Total → Total
  apply e c (g , z) = tag (g + e) (eval g e z .fst c)
  coefficient-path : {f e : ℕ} (p : f ≡ e) (c : A f) (z : Total) → apply f c z ≡ apply e (subst A p c) z
  coefficient-path {f} p c z = J (λ e p → apply f c z ≡ apply e (subst A p c) z)
    (cong (λ v → apply f v z) (sym (substRefl c))) p

  private
    axis : (g e : ℕ) (θ : BasisWord e) → AbGroupHom (Y g) (Y (g + e))
    axis g zero θ = Grade.At.hom Y (sym (+-zero g))
    axis g (suc a) θ = compGroupHom (P.At.action range a θ g s) (Grade.At.hom Y (+-comm (suc a) g))
    axis-agrees : (g e : ℕ) (θ : BasisWord e) (z : V g) → F.Bar.action range s g e θ z ≡ axis g e θ .fst z
    axis-agrees g zero θ z = refl
    axis-agrees g (suc a) θ z = refl
  module In (g e : ℕ) where
    private
      named : (θ : BasisWord e) (z : V g) → eval g e z .fst (Words.word e θ) ≡ axis g e θ .fst z
      named θ z = E.At.In.named range s g e z θ ∙ axis-agrees g e θ z
      module U = AbGroupStr (Y g .snd)
      module T = AbGroupStr (Y (g + e) .snd)
      add : (x y : V g) (a : A e) → eval g e (U._+_ x y) .fst a ≡ T._+_ (eval g e x .fst a) (eval g e y .fst a)
      add x y = Words.At.complete e (Y (g + e)) lhs rhs tests
        where
        lhs = eval g e (U._+_ x y)
        rhs = addGroupHom (Op.At.Free e) (Y (g + e)) (eval g e x) (eval g e y)
        tests : (θ : BasisWord e) → lhs .fst (Words.word e θ) ≡ rhs .fst (Words.word e θ)
        tests θ = named θ (U._+_ x y) ∙ IsGroupHom.pres· (axis g e θ .snd) x y ∙ cong₂ T._+_ (sym (named θ x)) (sym (named θ y))
    action : (c : A e) → AbGroupHom (Y g) (Y (g + e))
    action c = (λ z → eval g e z .fst c) , makeIsGroupHom (λ x y → add x y c)

  unit : (z : Total) → apply 0 Unit.unit z ≡ z
  unit (g , x) = cong (tag (g + 0)) (E.At.In.named range s g 0 x Unit.unitWord) ∙ sym (cast (sym (+-zero g)) x)
  zero-coefficient : (g e : ℕ) (x : V g) → eval g e x .fst (AbGroupStr.0g (Op.At.Free e .snd)) ≡ AbGroupStr.0g (Y (g + e) .snd)
  zero-coefficient g e x = IsGroupHom.pres1 (eval g e x .snd)

  basis-positive : (g a : ℕ) (θ : BasisWord (suc a)) (z : V g) →
    apply (suc a) (Words.word (suc a) θ) (tag g z) ≡ tag (suc a + g) (P.At.action range a θ g s .fst z)
  basis-positive g a θ z = cong (tag (g + suc a)) (E.At.In.named range s g (suc a) z θ) ∙ sym (cast (+-comm (suc a) g) _)

  positive : (g a : ℕ) (c : A (suc a)) (z : V g) →
    apply (suc a) c (tag g z) ≡ tag (suc a + g) (C.At.acts-on range a g s z .fst c)
  positive g a c z = cong (tag (g + e)) (Words.At.complete e (Y (g + e)) left right test c) ∙ sym (cast p _)
    where
    e = suc a
    p = +-comm e g
    left = eval g e z
    right = compGroupHom (C.At.acts-on range a g s z) (Grade.At.hom Y p)
    test : (θ : BasisWord e) → left .fst (Words.word e θ) ≡ right .fst (Words.word e θ)
    test θ = E.At.In.named range s g e z θ ∙ cong (subst V p) (sym (C.At.on-basis range a g s θ z))
