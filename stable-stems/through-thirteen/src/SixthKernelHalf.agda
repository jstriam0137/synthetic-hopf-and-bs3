{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixthKernelHalf where

-- An extension of W₆ across Cη₁₁ converts the marked equality
-- iε = 2Vν into a halving formula in π₁₉(S⁶). The half itself
-- is a right ν₁₆-product with an element of π₁₆(S⁶).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import SuspendedClasses using (up∙; normalize; compose; pointed)
open import SixthReflection using (A; E₆)
open import SixthSuspensionKernel using (module W)
open import SixthKernelEpsilon using (wε; kills-eta; attach)
open import LowProducts using (module StableRight; ν)
import ConeSuspension
import EighthStem as Eight
import Epsilon
import ConeMarked as M
open IsGroupHom
open S using (∣_∣₂)

B = π'Gr 15 (S₊∙ 6)
by-ν = StableRight.precompose 3 11 (ν 11) (S₊∙ 6)

private
  module C = ConeSuspension.At M.η₁₀
  module D = PointedArrow (C.map 1)
  module K = PointedArrow M.η₁₀
  e = ≃∙map (C.equiv 1)

  module With (p : W.w ∘∙ C.map 1 ≡ const∙ _ _) where
    u = D.specified-extension W.w p
    f = u ∘∙ e
    project = compGroupHom (suspMapπ'Hom {A = M.Cη₁₀} 17) (π'∘∙Hom 18 f)
    x : fst B
    x = fst (π'∘∙Hom 15 f) (S.map (suspMap 14) Eight.Cone.V)

    abstract
      restrict : (g : π' 18 (S₊∙ 10)) → fst attach g ≡ fst project (fst Eight.i₊ g)
      restrict = S.elim (λ _ → S.isSetPathImplicit) λ g →
        pointed (isConnectedSubtr 3 4 (sphereConnected 6))
          (W.w ∘∙ suspMap 17 g) (f ∘∙ suspMap 17 (K.quotient ∘∙ g)) (funExt λ y →
          cong (fst W.w) (cong (λ h → fst h y) (sym (normalize 17 g)))
          ∙ cong (fst u) (sym (C.bottom 1 (fst (up∙ 1 g) y)))
          ∙ cong (fst f) (cong (λ h → fst h y) (sym (compose 1 K.quotient g)
            ∙ normalize 17 (K.quotient ∘∙ g))))

      compute : (v : π' 15 M.Cη₁₀) → fst project (S.map (_∘∙ M.ν₁₅) v) ≡
        fst by-ν (fst (π'∘∙Hom 15 f) (S.map (suspMap 14) v))
      compute = S.elim (λ _ → S.isSetPathImplicit) λ v →
        cong ∣_∣₂ (cong (f ∘∙_) (sym (normalize 17 (v ∘∙ M.ν₁₅)) ∙ compose 1 v M.ν₁₅
          ∙ cong₂ _∘∙_ (normalize 14 v) (normalize 17 M.ν₁₅))
          ∙ sym (∘∙-assoc f (suspMap 14 v) (suspMap 17 M.ν₁₅)))

      formula : pos 2 ℤ[ A ]· fst by-ν x ≡ wε
      formula = sym (restrict Epsilon.ε ∙ cong (fst project) Epsilon.detect
        ∙ homPresℤ· project Eight.Cone.Vν (pos 2)
        ∙ cong (pos 2 ℤ[ A ]·_) (compute Eight.Cone.V))

abstract
  half : T.∥ Σ[ x ∈ fst B ] pos 2 ℤ[ A ]· fst by-ν x ≡ wε ∥₁
  half = T.map (λ p → With.x p , With.formula p) (Iso.fun S.PathIdTrunc₀Iso kills-eta)
