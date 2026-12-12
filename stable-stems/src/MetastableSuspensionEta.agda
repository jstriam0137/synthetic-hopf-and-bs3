{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module MetastableSuspensionEta where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Unit
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout
open import Cubical.HITs.Susp
open import Cubical.HITs.Join
open import Cubical.HITs.Wedge
open import Cubical.HITs.Sn
open import Cubical.HITs.Sn.Multiplication
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Whitehead
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap
open import Cubical.Algebra.Group.Morphisms
open import HopfKernel.AttachmentKernel using (post-surjective)
import HopfKernel.Brunerie as EHP

module W = EHP.Critical 0

-- The attaching-sphere model uses S³ as its domain. The James model
-- uses S¹*S¹. The change below is the sphere/join coordinate change
-- of Critical 0, with the full degree-six connectivity retained.
private
  tojoin = sphere→Join 1 1
  pre = [_∣_]-pre {n = 1} {m = 1} (idfun∙ (S₊∙ 2)) (idfun∙ (S₊∙ 2))

  fold-to-pre : (x : join (S₊ 1) (S₊ 1)) → fold⋁ (W.Model.W x) ≡ fst pre x
  fold-to-pre (inl x) = refl
  fold-to-pre (inr x) = refl
  fold-to-pre (push a b i) j = helper j i
    where
    helper : cong (fold⋁ ∘ W.Model.W) (push a b) ≡ (σS b ∙ refl) ∙ σS a ∙ refl
    helper = cong-∙∙ fold⋁ _ _ _ ∙ doubleCompPath≡compPath _ _ _
      ∙ cong₂ _∙_ (rUnit _) (sym (lUnit (σS a)) ∙ rUnit (σS a))

  charts : W.Att.C ≃ W.Model.C
  charts = pushoutEquiv _ _ _ _
    (isoToEquiv (invIso (IsoSphereJoin 1 1))) (idEquiv Unit) (idEquiv (S₊ 2)) refl
    (funExt (λ s → sym (fold-to-pre (tojoin s))))

  module J = W.Model.LoopComparison 2 (sphereConnected 2) (isConnectedSubtr 2 1 (sphereConnected 2))
  unit = toSuspPointed (S₊∙ 2)

  read : (W.Att.C , inl tt) →∙ Ω (S₊∙ 3)
  fst read = J.cell→Ω ∘ fst charts
  snd read = cong (fst read) (push (ptSn 3)) ∙ J.bottom-is-suspension-unit _ ∙ snd unit

  read-onto : isSurjective (π'∘∙Hom 3 read)
  read-onto = post-surjective 3 read (isConnectedFunSubtr 5 1 _
    (isConnectedComp _ _ _ J.cell→Ω-connected (isEquiv→isConnected _ (snd charts) 6)))

  on-bottom : (x : π' 4 (S₊∙ 2)) →
    fst (π'∘∙Hom 3 read) (fst (π'∘∙Hom 3 W.Att.bottom) x) ≡ fst (π'∘∙Hom 3 unit) x
  on-bottom = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂
    (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ s → J.bottom-is-suspension-unit (fst g s)))

  adj = ST.setTruncIso (botᵣIso {A = S₊∙ 2} 4)

  adjoint-suspension : (x : π' 4 (S₊∙ 2)) →
    Iso.fun adj (fst (π'∘∙Hom 3 unit) x) ≡ fst (suspMapπ'Hom {A = S₊∙ 2} 3) x
  adjoint-suspension = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
    cong ST.∣_∣₂ (ΣPathP (funExt (λ { north → refl ; south → refl ; (merid a i) → refl }) , refl))

suspension-onto-from-bottom : isSurjective (π'∘∙Hom 3 W.Att.bottom) →
  isSurjective (suspMapπ'Hom {A = S₊∙ 2} 3)
suspension-onto-from-bottom bottom y = PT.rec PT.squash₁ (λ { (z , p) → PT.map
  (λ { (x , q) → x , sym (adjoint-suspension x) ∙ cong (Iso.fun adj)
    (sym (on-bottom x) ∙ cong (fst (π'∘∙Hom 3 read)) q ∙ p) ∙ Iso.sec adj y }) (bottom z) })
  (read-onto (Iso.inv adj y))
