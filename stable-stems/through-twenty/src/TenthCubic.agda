{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthCubic where

import LoopFibreExtension
open import Cubical.HITs.Sn using (sphereConnected)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)

-- The integral cubic class on ΩS¹¹ generates degree thirty with
-- arbitrary coefficients. Its triple restricts to zero on the
-- James fibre. On relative spheres we can cancel three over ℤ.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEq; secEq)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Int.Properties using (·Comm; ·suc→0)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_; coHomGr; rUnitₖ)
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_; _⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
open import CellObstruction using (Null)
open import TenLetterRestriction using (U; V; encode; u)
open import CohomologyCoordinates using (Coordinates; realize; transport-coordinates; module With)
open import DividedCoordinates using (cup)
import JamesWordClasses
open JamesWordClasses.At 8 using (quadratic)
import TenLetterTest as Test
import FibreTransgression
import IntegralWordCoordinate
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
open import Cubical.ZCohomology.Base using (coHom)
open import Cubical.ZCohomology.GroupStructure using (_+ₕ_; rUnitₕ)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity

private
  module Basis = IntegralWordCoordinate.At.With 6 tt encode 2
  module Q = IntegralWordCoordinate.At.C.P 6 tt
  open Q using (linear)
  K = coHomK 30
  triple : K → K
  triple x = x +ₖ (x +ₖ x)
  t : U → K
  t = Basis.coordinate

  commute : {B : Type₀} (x y : coHom 10 B) → x ⌣ y ≡ y ⌣ x
  commute {B} x y = gradedComm-⌣ 10 10 x y
    ∙ cong (λ p → subst (λ n → coHom n B) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 10 10) refl)
    ∙ transportRefl _
  H = coHomGr 30 (S₊ 30)
  e = Hⁿ-Sⁿ≅ℤ 29
  d = GroupIso→GroupHom e
  abstract
    cancel : (x : fst H) → pos 3 ℤ[ H ]· x ≡ S.∣ (λ _ → 0ₖ 30) ∣₂ →
      x ≡ S.∣ (λ _ → 0ₖ 30) ∣₂
    cancel x p = sym (Iso.ret (fst e) x) ∙ cong (Iso.inv (fst e))
      (·suc→0 (fst d x) 2 (·Comm _ _ ∙ ℤ·≡· (pos 3) _
        ∙ sym (homPresℤ· d x (pos 3)) ∙ cong (fst d) p ∙ IsGroupHom.pres1 (snd d))
        ∙ sym (IsGroupHom.pres1 (snd d))) ∙ Iso.ret (fst e) _

    sphere : (w : S₊ 30 → K) → Null (triple ∘ w) → Null w
    sphere w p = T.map (0ₖ 30 ,_) (Iso.fun S.PathIdTrunc₀Iso
      (cancel S.∣ w ∣₂ (cong S.∣_∣₂ (funExt λ x → cong (w x +ₖ_) (cong (w x +ₖ_) (rUnitₖ 30 (w x))))
        ∙ T.rec (S.squash₂ _ _) (λ { (v , q) → cong S.∣_∣₂ q
          ∙ T.rec (S.squash₂ _ _) (λ r → cong S.∣_∣₂ (funExt λ _ → r))
            (inhabited (isConnectedSubtr 1 29 (isConnectedPath 30 (isConnectedKn 29) v (0ₖ 30)))) }) p)))

module On (h : U → V) (p : S.∣ u ∘ h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
  (j : S₊ 10 → fiber h refl) (cj : isConnectedFun 29 j) (c : fiber h refl) where
  private
    F = fiber h refl
    module R = FibreTransgression.At.On 10 17 j c

    abstract
      product : S.∣ (λ w → linear (fst encode w) ⌣ₖ u (h w)) ∣₂ ≡ S.∣ triple ∘ t ∣₂
      product = cong (S.∣ linear ∘ fst encode ∣₂ ⌣_) (p ∙ cong (S.map (_∘ fst encode))
        (Test.two quadratic Q.quadratic (λ _ _ → refl)))
        ∙ Q.Even.divided commute 1 (fst encode)
        ∙ cong (S.∣ t ∣₂ +ₕ_) (cong (S.∣ t ∣₂ +ₕ_) (rUnitₕ 30 S.∣ t ∣₂))

      vanish : (u refl ≡ 0ₖ 20) → (x : F) → linear (fst encode (fst x)) ⌣ₖ u (h (fst x)) ≡ 0ₖ 30
      vanish b x = cong (linear (fst encode (fst x)) ⌣ₖ_) (cong u (snd x) ∙ b)
        ∙ ⌣ₖ-0ₖ 10 20 (linear (fst encode (fst x)))

      zero : S.∣ triple ∘ t ∘ fst ∣₂ ≡ S.∣ (λ (_ : F) → 0ₖ 30) ∣₂
      zero = cong (S.map (λ (w : U → K) → (λ (x : F) → w (fst x)))) (sym product)
        ∙ T.rec (S.squash₂ _ _) (λ b → cong S.∣_∣₂ (funExt (vanish b)))
          (inhabited (isConnectedSubtr 1 19 (isConnectedPath 20 (isConnectedKn 19) (u refl) (0ₖ 20))))

      quiet : R.Quiet (t ∘ fst)
      quiet = R.Post.reflect triple (t ∘ fst) sphere
        (T.rec (R.prop _) (λ q → subst R.Quiet (sym q) (R.constant (isConnectedKn 29) (0ₖ 30)))
          (Iso.fun S.PathIdTrunc₀Iso zero))

  abstract
    factor : (A : AbGroup ℓ-zero) (g : U → EM A 30) →
      T.∥ Σ[ k ∈ (K → EM A 30) ] (k ∘ t ≡ g) ∥₁
    factor A g = T.map (fst (invEq b S.∣ g ∣₂) ,_)
      (Iso.fun S.PathIdTrunc₀Iso (secEq b S.∣ g ∣₂))
      where
      b : (coHomK-ptd 30 →∙ EM∙ A 30) ≃ S.∥ (U → EM A 30) ∥₂
      b = realize 30 t (EM∙ A 30) , Basis.basis A

    pull : (A : AbGroup ℓ-zero) (g : U → EM A 30) → R.Quiet (g ∘ fst)
    pull A g = T.rec (R.prop _) (λ { (k , q) → subst R.Quiet
      (cong (λ (w : U → EM A 30) (x : F) → w (fst x)) q)
      (R.Post.preserve k (t ∘ fst) (isConnectedKn 29) (isConnectedEM {G' = A} 30) quiet) })
      (factor A g)

    every : (A : AbGroup ℓ-zero) (f : F → EM A 30) → R.Quiet f
    every A f = T.rec (R.prop f) (λ { (g , w) → subst R.Quiet (funExt w) (pull A g) })
      (LoopFibreExtension.On.extend 10 19 12 h j (isConnectedFunSubtr 12 17 j cj)
        (isConnectedFunSubtr 32 8 _ (isConnectedσ 19 {A = S₊∙ 20} (sphereConnected 20)))
        (isConnectedEM {G' = A} 30) (isConnectedSubtr 13 18 (isConnectedEM {G' = A} 30))
        (hLevelEM A 30) f)
