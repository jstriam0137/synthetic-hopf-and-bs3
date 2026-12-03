{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.DerivedStableTriangle where

-- Degreewise algebraic derivation of the stable graded couple. The
-- derived groups are actual images and actual kernel/image quotients.
-- The boundary domain is ker(i), mapped by j into the layer. At indices
-- where the preceding layer exists, exactness identifies these boundaries
-- with the image of the ordinary previous differential.
-- All three derived exactness assertions are diagram chases with merely
-- inhabited lifts; they do not choose representatives of quotient sets.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.Homology as Homology
open import HopfInvariantOne.Serre.StableExactCouple using (Couple; advance)
import HopfInvariantOne.Serre.StableExactCouple as Stable

open import HopfInvariantOne.Serre.ImageGroups using (module ImageOf)

module Construction {r : ℕ} {ℓ : Level} (C : Couple r ℓ) (N q t : ℕ) where
  open Couple C
  private
    module P = Stable.Construction C
    q₁ = suc q
    q₂ = advance r q₁
    q₂₋ = suc (r + q₁)

    D = Absolute N q₁ t
    DL = Absolute N q t
    DM = Absolute N (suc q₁) t
    DR = Absolute (suc N) q₂ t
    DR⁺ = Absolute (suc N) (suc q₂) t
    DR⁻ = Absolute (suc N) q₂₋ t
    E = Layer N q₁ t
    ER = Layer (suc N) q₂ t

    i = step N q t
    i⁺ = step N q₁ t
    j = connecting N q₁ t
    k = inclusion N q₁ t
    jR = connecting (suc N) q₂ t
    iR = step (suc N) q₂ t
    iR⁻ = step (suc N) q₂₋ t
    module Dg = AbGroupStr (D .snd)

  Kernel : AbGroup ℓ
  Kernel = Group→AbGroup (kerGroup i)
    (λ x y → kerGroup≡ i (Dg.+Comm (x .fst) (y .fst)))

  kernel-to-layer : AbGroupHom Kernel E
  kernel-to-layer .fst x = j .fst (x .fst)
  kernel-to-layer .snd = makeIsGroupHom
    (λ x y → IsGroupHom.pres· (j .snd) (x .fst) (y .fst))

  complex : Homology.ShortComplex ℓ
  complex .Homology.ShortComplex.Incoming = Kernel
  complex .Homology.ShortComplex.Middle = E
  complex .Homology.ShortComplex.Outgoing = ER
  complex .Homology.ShortComplex.incoming = kernel-to-layer
  complex .Homology.ShortComplex.outgoing = P.differential N q₁ t
  complex .Homology.ShortComplex.square-zero x =
    cong (jR .fst) (inclusion-after-connecting N q₁ t (x .fst))
    ∙ IsGroupHom.pres1 (jR .snd)

  module H = Homology.Construction complex
  module L = ImageOf D DL i
  module M = ImageOf DM D i⁺
  module R = ImageOf DR⁺ DR iR
  module O = ImageOf DR DR⁻ iR⁻
  module Lg = AbGroupStr (L.group .snd)
  module Rg = AbGroupStr (R.group .snd)
  module Og = AbGroupStr (O.group .snd)

  private
    module DLg = AbGroupStr (DL .snd)
    module Eg = AbGroupStr (E .snd)
    module DRg = AbGroupStr (DR .snd)
    module ERg = AbGroupStr (ER .snd)
    module DLT = GroupTheory (AbGroup→Group DL)
    module DRT = GroupTheory (AbGroup→Group DR)

    i-minus : (x y : D .fst) → i .fst (x Dg.- y) ≡ i .fst x DLg.- i .fst y
    i-minus x y = IsGroupHom.pres· (i .snd) x (Dg.- y)
      ∙ cong (DLg._+_ (i .fst x)) (IsGroupHom.presinv (i .snd) y)

    j-minus : (x y : D .fst) → j .fst (x Dg.- y) ≡ j .fst x Eg.- j .fst y
    j-minus x y = IsGroupHom.pres· (j .snd) x (Dg.- y)
      ∙ cong (Eg._+_ (j .fst x)) (IsGroupHom.presinv (j .snd) y)

    k-minus : (x y : E .fst) → k .fst (x Eg.- y) ≡ k .fst x DRg.- k .fst y
    k-minus x y = IsGroupHom.pres· (k .snd) x (Eg.- y)
      ∙ cong (DRg._+_ (k .fst x)) (IsGroupHom.presinv (k .snd) y)

    subtract-zero : (x : DL .fst) → x DLg.- DLg.0g ≡ x
    subtract-zero x = cong (DLg._+_ x) DLT.inv1g ∙ DLg.+IdR x

  absolute-cycle : D .fst → H.Cycles .fst
  absolute-cycle x = j .fst x ,
    cong (jR .fst) (inclusion-after-connecting N q₁ t x)
    ∙ IsGroupHom.pres1 (jR .snd)

  preimage-class-independent : (a : L.group .fst)
    (u v : Σ[ x ∈ D .fst ] i .fst x ≡ a .fst)
    → H.class (absolute-cycle (u .fst)) ≡ H.class (absolute-cycle (v .fst))
  preimage-class-independent a (u , iu) (v , iv) =
    SQ.eq/ (absolute-cycle u) (absolute-cycle v)
      PT.∣ (u Dg.- v , i-minus u v ∙ cong₂ DLg._-_ iu iv ∙ DLg.+InvR (a .fst)) ,
        H.cycle≡ (j-minus u v) ∣₁

  LayerValue : L.group .fst → Type ℓ
  LayerValue a = Σ[ value ∈ H.Homology .fst ]
    ((u : Σ[ x ∈ D .fst ] i .fst x ≡ a .fst)
      → H.class (absolute-cycle (u .fst)) ≡ value)

  layer-value-isProp : (a : L.group .fst) → isProp (LayerValue a)
  layer-value-isProp a (v , pv) (w , pw) =
    Σ≡Prop (λ _ → isPropΠ λ _ → H.Hg.is-set _ _)
      (PT.rec (H.Hg.is-set _ _) (λ u → sym (pv u) ∙ pw u) (a .snd))

  determined-layer-value : (a : L.group .fst) → LayerValue a
  determined-layer-value a = PT.rec (layer-value-isProp a)
    (λ u → H.class (absolute-cycle (u .fst)) , λ v → preimage-class-independent a v u)
    (a .snd)

  derived-layer-function : L.group .fst → H.Homology .fst
  derived-layer-function a = determined-layer-value a .fst

  derived-layer-compute : (a : L.group .fst) (x : D .fst)
    → i .fst x ≡ a .fst
    → derived-layer-function a ≡ H.class (absolute-cycle x)
  derived-layer-compute a x p = sym (determined-layer-value a .snd (x , p))

  derived-layer-additive : (a b : L.group .fst)
    → derived-layer-function (a Lg.+ b)
      ≡ derived-layer-function a H.Hg.+ derived-layer-function b
  derived-layer-additive a b = PT.rec2 (H.Hg.is-set _ _)
    (λ { (u , iu) (v , iv) →
      derived-layer-compute (a Lg.+ b) (u Dg.+ v)
        (IsGroupHom.pres· (i .snd) u v ∙ cong₂ DLg._+_ iu iv)
      ∙ cong H.class (H.cycle≡ (IsGroupHom.pres· (j .snd) u v))
      ∙ cong₂ H.Hg._+_ (sym (derived-layer-compute a u iu)) (sym (derived-layer-compute b v iv)) })
    (a .snd) (b .snd)

  derived-layer : AbGroupHom L.group H.Homology
  derived-layer = derived-layer-function , makeIsGroupHom derived-layer-additive

  cycle-boundary : H.Cycles .fst → R.group .fst
  cycle-boundary x = k .fst (x .fst) ,
    exact-connecting (suc N) q₂ t (k .fst (x .fst)) (x .snd)

  cycle-boundary-respects : (x y : H.Cycles .fst) → H.Relation x y
    → cycle-boundary x ≡ cycle-boundary y
  cycle-boundary-respects x y = PT.rec (Rg.is-set _ _)
    (λ { (e , de) → R.image≡
      (DRT.·CancelR (DRg.- k .fst (y .fst))
        (sym (k-minus (x .fst) (y .fst))
          ∙ sym (cong (k .fst) (cong fst de))
          ∙ inclusion-after-connecting N q₁ t (e .fst)
          ∙ sym (DRg.+InvR (k .fst (y .fst))))) })

  derived-boundary-function : H.Homology .fst → R.group .fst
  derived-boundary-function = SQ.rec Rg.is-set cycle-boundary cycle-boundary-respects

  derived-boundary-additive : (x y : H.Homology .fst)
    → derived-boundary-function (x H.Hg.+ y)
      ≡ derived-boundary-function x Rg.+ derived-boundary-function y
  derived-boundary-additive = SQ.elimProp2 (λ _ _ → Rg.is-set _ _)
    (λ x y → R.image≡ (IsGroupHom.pres· (k .snd) (x .fst) (y .fst)))

  derived-boundary : AbGroupHom H.Homology R.group
  derived-boundary = derived-boundary-function , makeIsGroupHom derived-boundary-additive

  derived-step-in : AbGroupHom M.group L.group
  derived-step-in .fst a = L.image (a .fst)
  derived-step-in .snd = makeIsGroupHom
    (λ a b → L.image≡ (IsGroupHom.pres· (i .snd) (a .fst) (b .fst)))

  derived-step-out : AbGroupHom R.group O.group
  derived-step-out .fst a = O.image (a .fst)
  derived-step-out .snd = makeIsGroupHom
    (λ a b → O.image≡ (IsGroupHom.pres· (iR⁻ .snd) (a .fst) (b .fst)))

  image-killed-by-layer : (a : M.group .fst) → j .fst (a .fst) ≡ Eg.0g
  image-killed-by-layer a = PT.rec (Eg.is-set _ _)
    (λ { (x , ix) → sym (cong (j .fst) ix) ∙ connecting-after-step N q₁ t x })
    (a .snd)

  right-image-killed-by-layer : (a : R.group .fst) → jR .fst (a .fst) ≡ ERg.0g
  right-image-killed-by-layer a = PT.rec (ERg.is-set _ _)
    (λ { (x , ix) → sym (cong (jR .fst) ix) ∙ connecting-after-step (suc N) q₂ t x })
    (a .snd)

  derived-layer-after-step : (a : M.group .fst)
    → derived-layer .fst (derived-step-in .fst a) ≡ H.Hg.0g
  derived-layer-after-step a = derived-layer-compute (L.image (a .fst)) (a .fst) refl
    ∙ cong H.class (H.cycle≡ (image-killed-by-layer a))

  derived-boundary-after-layer : (a : L.group .fst)
    → derived-boundary .fst (derived-layer .fst a) ≡ Rg.0g
  derived-boundary-after-layer a = PT.rec (Rg.is-set _ _)
    (λ { (x , ix) → cong (derived-boundary .fst) (derived-layer-compute a x ix)
      ∙ R.image≡ (inclusion-after-connecting N q₁ t x) }) (a .snd)

  derived-step-after-boundary : (x : H.Homology .fst)
    → derived-step-out .fst (derived-boundary .fst x) ≡ Og.0g
  derived-step-after-boundary = SQ.elimProp (λ _ → Og.is-set _ _)
    (λ x → O.image≡ (step-after-inclusion N q₁ t (x .fst)))

  derived-exact-layer : (a : L.group .fst) → isInKer derived-layer a
    → isInIm derived-step-in a
  derived-exact-layer a null = PT.rec PT.squash₁ on-preimage (a .snd)
    where
    on-preimage : (Σ[ x ∈ D .fst ] i .fst x ≡ a .fst) → isInIm derived-step-in a
    on-preimage (x , ix) = PT.rec PT.squash₁ on-boundary
      (H.class-zero→image (absolute-cycle x) (sym (derived-layer-compute a x ix) ∙ null))
      where
      on-boundary : (Σ[ e ∈ Kernel .fst ] H.boundaryHom .fst e ≡ absolute-cycle x)
        → isInIm derived-step-in a
      on-boundary (e , de=jx) = PT.map
        (λ { (v , iv) → M.image v , L.image≡
          (cong (i .fst) iv ∙ i-minus x (e .fst)
            ∙ cong₂ DLg._-_ ix (e .snd)
            ∙ subtract-zero (a .fst)) })
        (exact-connecting N q₁ t (x Dg.- e .fst)
          (j-minus x (e .fst)
            ∙ cong (Eg._-_ (j .fst x)) (cong fst de=jx)
            ∙ Eg.+InvR (j .fst x)))

  derived-exact-boundary : (x : H.Homology .fst) → isInKer derived-boundary x
    → isInIm derived-layer x
  derived-exact-boundary = SQ.elimProp (λ _ → isPropΠ λ _ → PT.squash₁)
    (λ x null → PT.map
      (λ { (a , ja=x) → L.image a , derived-layer-compute (L.image a) a refl
        ∙ cong H.class (H.cycle≡ ja=x) })
      (exact-inclusion N q₁ t (x .fst) (cong fst null)))

  derived-exact-step : (a : R.group .fst) → isInKer derived-step-out a
    → isInIm derived-boundary a
  derived-exact-step a null = PT.map
    (λ { (e , ke=a) →
      let cycle = e , cong (jR .fst) ke=a ∙ right-image-killed-by-layer a
      in H.class cycle , R.image≡ ke=a })
    (exact-step N q₁ t (a .fst) (cong fst null))
