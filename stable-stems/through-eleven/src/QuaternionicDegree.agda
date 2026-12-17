{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module QuaternionicDegree where

-- The integral Hopf invariant measures the second axis of the wedge.
-- It vanishes on the suspended first axis, has absolute value one on
-- q, and reads two up to sign on the looped Whitehead square.
open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (cong-∙∙; rUnit; lUnit)
open import Cubical.Data.Int using (ℤ; pos; abs; abs·; ·IdR)
open import Cubical.HITs.Sn using (S₊; S₊∙; σS; sphereConnected)
open import Cubical.HITs.Sn.Degree using (degree)
open import Cubical.HITs.Sn.Multiplication using (sphere→Join)
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.HITs.Join using (join; inl; inr; push)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω→; Ω→∘)
open import Cubical.Homotopy.Whitehead using ([_∣_]-pre)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; ∙Π)
open import Cubical.Homotopy.Group.SuspensionMap using (bot□; botᵣIso; hom-botᵣ⁻; hom-botᵣ⁻')
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (fiber-inclusion; loop-fiber-projection)
open import SuspendedClasses using (pointed)
open import HopfKernel.Brunerie using (module Quaternionic)
open import HopfKernel.WhiteheadSquare using (module Four)
import StemSeven.JamesSuspension as J
import CayleyDicksonPointedProjection as Hopf
import SevenFibreHopf
import SphereWeight
open import QuaternionicAxes
open import QuaternionicRim using (Lift; w; module At)

private
  module W = Quaternionic
  open IsGroupHom
  pre = [_∣_]-pre {n = 3} {m = 3} (idfun∙ M.X) (idfun∙ M.X)

  fold-to-pre : (x : join (S₊ 3) (S₊ 3)) → fold⋁ (M.J₂.W x) ≡ fst pre x
  fold-to-pre (inl x) = refl
  fold-to-pre (inr x) = refl
  fold-to-pre (push a b i) j = helper j i
    where
    helper : cong (fold⋁ ∘ M.J₂.W) (push a b) ≡ (σS b ∙ refl) ∙ σS a ∙ refl
    helper = cong-∙∙ fold⋁ _ _ _ ∙ doubleCompPath≡compPath _ _ _
      ∙ cong₂ _∙_ (rUnit _) (sym (lUnit (σS a)) ∙ rUnit (σS a))

  U = S₊∙ 6 →∙ X
  R = π'Gr 5 X
  G = π'Gr 5 (S₊∙ 6)
  A = botᵣIso {A = S₊∙ 3} 6
  H = GroupHom-HopfInvariant-π' 2
  module D = SevenFibreHopf.Adj (S₊∙ 3) 5
  read = compGroupHom D.up H
  top = compGroupHom (π'∘∙Hom 5 other) read
  module V = GroupStr (snd ℤGroup)
  a = fiber-inclusion M.bottom ∘∙ M.rim
  gen = ST.∣ idfun∙ (S₊∙ 6) ∣₂

  abstract
    square : ST.∣ a ∣₂ ≡ W.square
    square = pointed (isConnectedSubtr 3 2 (sphereConnected 4)) a W.w
      (funExt λ s → fold-to-pre (sphere→Join 3 3 s))

    looped : w ≡ Iso.inv A a
    looped = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ z →
      cong (λ h → fst h (fst (Ω→ M.rim) (fst (toSuspPointed (S₊∙ 6)) z)))
        (loop-fiber-projection 1 M.bottom)
      ∙ sym (Ω→∘ (fiber-inclusion M.bottom) M.rim (fst (toSuspPointed (S₊∙ 6)) z)))

    rim-value : abs (fst read ST.∣ w ∣₂) ≡ 2
    rim-value = cong (abs ∘ fst H) (cong (fst D.up) (cong ST.∣_∣₂ looped)
      ∙ cong ST.∣_∣₂ (Iso.sec A a) ∙ square) ∙ Four.whitehead-invariant

    low : (v : S₊∙ 6 →∙ S₊∙ 3) → fst read ST.∣ unit ∘∙ v ∣₂ ≡ pos 0
    low v = cong (fst H) (cong ST.∣_∣₂ (sym (bot□ 5 v))) ∙ J.first-invariant ST.∣ v ∣₂

    high : abs (fst top gen) ≡ 1
    high = cong (abs ∘ fst read) (cong ST.∣_∣₂ (∘∙-idˡ other ∙
      →∙Homogeneous≡ (isHomogeneousPath _ _) (refl {x = fst (Iso.inv A q)})))
      ∙ cong (abs ∘ fst H) (cong ST.∣_∣₂ (Iso.sec A q))
      ∙ J.unit q Hopf.Q.fibre-merely-pointed-sphere

    plus : (f g : U) (x : S₊ 6) → fst (∙Π f g) x ≡ fst f x ∙ fst g x
    plus f g x = cong (λ h → fst h x)
      (cong₂ ∙Π (sym (Iso.ret A f)) (sym (Iso.ret A g))
        ∙ sym (hom-botᵣ⁻' {A = S₊∙ 3} 5 (Iso.fun A f) (Iso.fun A g))
        ∙ hom-botᵣ⁻ {A = S₊∙ 3} 6 (Iso.fun A f) (Iso.fun A g))
      ∙ cong₂ _∙_ (cong (λ h → fst h x) (Iso.ret A f)) (cong (λ h → fst h x) (Iso.ret A g))

    value : (v : Lift) → fst read ST.∣ w ∣₂ ≡ fst top ST.∣ π₂ ∘∙ fst v ∣₂
    value (σ , p) = cong (fst read) (cong ST.∣_∣₂ (sym p ∙
        →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → sym (plus l r x))))
      ∙ pres· (snd read) ST.∣ l ∣₂ ST.∣ r ∣₂ ∙ cong (fst read ST.∣ l ∣₂ V.·_) (low (π₁ ∘∙ σ))
      ∙ V.·IdR _
      where
      l r : U
      l = other ∘∙ (π₂ ∘∙ σ)
      r = unit ∘∙ (π₁ ∘∙ σ)

abstract
  degree-two : (v : Lift) → abs (degree 6 (fst (π₂ ∘∙ At.σ v))) ≡ 2
  degree-two v = SphereWeight.At.result 5 top high (π₂ ∘∙ fst v) ∙ cong abs (sym (value v)) ∙ rim-value
