{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.ExactCouple.FiniteWindow where

-- Degree-typed secondary differential. Source and target have different
-- groups, so no infinite/global exact couple or direct sum is required.
-- This is the finite algebra needed between filtrations s and s+2.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.ExactCouple.FiniteBase as FB

private
  variable
    ℓ : Level

record SecondaryWindow (ℓ : Level) : Type (ℓ-suc ℓ) where
  field
    source target : H.ShortComplex ℓ
    B C : AbGroup ℓ
  private
    module S = H.ShortComplex source
    module T = H.ShortComplex target
    module Bg = AbGroupStr (B .snd)
    module Cg = AbGroupStr (C .snd)
    module Og = AbGroupStr (S.Outgoing .snd)
    module Pg = AbGroupStr (T.Outgoing .snd)
  field
    boundary : AbGroupHom S.Middle B
    step : AbGroupHom C B
    layer : AbGroupHom C T.Middle
    priorBoundary : AbGroupHom T.Incoming C
    nextLayer : AbGroupHom B S.Outgoing

    source-outgoing : (e : S.Middle .fst)
      → nextLayer .fst (boundary .fst e) ≡ S.outgoing .fst e
    target-incoming : (e : T.Incoming .fst)
      → layer .fst (priorBoundary .fst e) ≡ T.incoming .fst e
    boundary-source-incoming : (e : S.Incoming .fst)
      → boundary .fst (S.incoming .fst e) ≡ Bg.0g
    target-outgoing-layer : (c : C .fst)
      → T.outgoing .fst (layer .fst c) ≡ Pg.0g
    nextLayer-after-step : (c : C .fst)
      → nextLayer .fst (step .fst c) ≡ Og.0g

    exact-next-layer : (b : B .fst) → nextLayer .fst b ≡ Og.0g
      → PT.∥ Σ[ c ∈ C .fst ] (step .fst c ≡ b) ∥₁
    exact-step : (c : C .fst) → step .fst c ≡ Bg.0g
      → PT.∥ Σ[ e ∈ T.Incoming .fst ] (priorBoundary .fst e ≡ c) ∥₁

module Construction (window : SecondaryWindow ℓ) where
  open SecondaryWindow window
  module S = H.ShortComplex source
  module T = H.ShortComplex target
  module SH = H.Construction source
  module TH = H.Construction target
  module Bg = AbGroupStr (B .snd)
  module Cg = AbGroupStr (C .snd)
  private
    module b = IsGroupHom (boundary .snd)
    module i = IsGroupHom (step .snd)
    module q = IsGroupHom (layer .snd)

  layer-cycle : C .fst → TH.Cycles .fst
  layer-cycle c = layer .fst c , target-outgoing-layer c

  CycleLift : SH.Cycles .fst → Type ℓ
  CycleLift x = Σ[ c ∈ C .fst ] (step .fst c ≡ boundary .fst (x .fst))

  lift-exists : (x : SH.Cycles .fst) → PT.∥ CycleLift x ∥₁
  lift-exists x = exact-next-layer (boundary .fst (x .fst))
    (source-outgoing (x .fst) ∙ x .snd)

  private
    step-minus : (u v : C .fst)
      → step .fst (u Cg.- v) ≡ step .fst u Bg.- step .fst v
    step-minus u v = i.pres· u (Cg.- v)
      ∙ cong (Bg._+_ (step .fst u)) (i.presinv v)

    layer-minus : (u v : C .fst)
      → layer .fst (u Cg.- v) ≡ layer .fst u TH.Mg.- layer .fst v
    layer-minus u v = q.pres· u (Cg.- v)
      ∙ cong (TH.Mg._+_ (layer .fst u)) (q.presinv v)

    boundary-minus : (x y : S.Middle .fst)
      → boundary .fst (x SH.Mg.- y) ≡ boundary .fst x Bg.- boundary .fst y
    boundary-minus x y = b.pres· x (SH.Mg.- y)
      ∙ cong (Bg._+_ (boundary .fst x)) (b.presinv y)

  lift-independent : (x : SH.Cycles .fst) (u v : CycleLift x)
    → TH.class (layer-cycle (u .fst)) ≡ TH.class (layer-cycle (v .fst))
  lift-independent x (u , iu) (v , iv) =
    SQ.eq/ (layer-cycle u) (layer-cycle v)
      (PT.map (λ { (e , be) → e , TH.cycle≡
        (sym (target-incoming e) ∙ cong (layer .fst) be ∙ layer-minus u v) })
        (exact-step (u Cg.- v)
          (step-minus u v ∙ cong₂ Bg._-_ iu iv
            ∙ Bg.+InvR (boundary .fst (x .fst)))))

  Value : SH.Cycles .fst → Type ℓ
  Value x = Σ[ value ∈ TH.Homology .fst ]
    ((u : CycleLift x) → TH.class (layer-cycle (u .fst)) ≡ value)

  value-isProp : (x : SH.Cycles .fst) → isProp (Value x)
  value-isProp x (v , pv) (w , pw) =
    Σ≡Prop (λ _ → isPropΠ (λ _ → TH.Hg.is-set _ _))
      (PT.rec (TH.Hg.is-set v w) (λ u → sym (pv u) ∙ pw u) (lift-exists x))

  determined-value : (x : SH.Cycles .fst) → Value x
  determined-value x = PT.rec (value-isProp x)
    (λ u → TH.class (layer-cycle (u .fst)) , λ v → lift-independent x v u)
    (lift-exists x)

  on-cycle : SH.Cycles .fst → TH.Homology .fst
  on-cycle x = determined-value x .fst

  on-cycle-compute : (x : SH.Cycles .fst) (u : CycleLift x)
    → on-cycle x ≡ TH.class (layer-cycle (u .fst))
  on-cycle-compute x u = sym (determined-value x .snd u)

  same-boundary : (x y : SH.Cycles .fst)
    → boundary .fst (x .fst) ≡ boundary .fst (y .fst)
    → on-cycle x ≡ on-cycle y
  same-boundary x y p = PT.rec (TH.Hg.is-set _ _)
    (λ { (u , iu) → on-cycle-compute x (u , iu)
      ∙ sym (on-cycle-compute y (u , iu ∙ p)) }) (lift-exists x)

  relation-same-boundary : (x y : SH.Cycles .fst) → SH.Relation x y
    → boundary .fst (x .fst) ≡ boundary .fst (y .fst)
  relation-same-boundary x y = PT.rec (Bg.is-set _ _)
    λ { (e , de) →
      GroupTheory.·CancelR (AbGroup→Group B) (Bg.- boundary .fst (y .fst))
        (sym (boundary-minus (x .fst) (y .fst))
          ∙ sym (cong (boundary .fst) (cong fst de))
          ∙ boundary-source-incoming e
          ∙ sym (Bg.+InvR (boundary .fst (y .fst)))) }

  d2 : SH.Homology .fst → TH.Homology .fst
  d2 = SQ.rec TH.Hg.is-set on-cycle
    (λ x y relation → same-boundary x y (relation-same-boundary x y relation))

  d2-compute : (x : SH.Cycles .fst) (c : C .fst)
    → step .fst c ≡ boundary .fst (x .fst)
    → d2 (SH.class x) ≡ TH.class (layer-cycle c)
  d2-compute x c p = on-cycle-compute x (c , p)

  d2-boundary-zero : (x : SH.Cycles .fst)
    → boundary .fst (x .fst) ≡ Bg.0g
    → d2 (SH.class x) ≡ TH.Hg.0g
  d2-boundary-zero x p = d2-compute x Cg.0g (i.pres1 ∙ sym p)
    ∙ cong TH.class (TH.cycle≡ q.pres1)

  on-cycle-additive : (x y : SH.Cycles .fst)
    → on-cycle (x SH.Zg.+ y) ≡ on-cycle x TH.Hg.+ on-cycle y
  on-cycle-additive x y = PT.rec2 (TH.Hg.is-set _ _)
    (λ { (u , iu) (v , iv) →
      on-cycle-compute (x SH.Zg.+ y)
        (u Cg.+ v , i.pres· u v ∙ cong₂ Bg._+_ iu iv
          ∙ sym (b.pres· (x .fst) (y .fst)))
      ∙ cong TH.class (TH.cycle≡ (q.pres· u v))
      ∙ cong₂ TH.Hg._+_ (sym (on-cycle-compute x (u , iu)))
          (sym (on-cycle-compute y (v , iv))) }) (lift-exists x) (lift-exists y)

  d2Hom : AbGroupHom SH.Homology TH.Homology
  d2Hom .fst = d2
  d2Hom .snd = makeIsGroupHom (SQ.elimProp2 (λ _ _ → TH.Hg.is-set _ _)
    on-cycle-additive)

  cycle-from-lift : (e : S.Middle .fst) (c : C .fst)
    → step .fst c ≡ boundary .fst e → SH.Cycles .fst
  cycle-from-lift e c p = e , sym (source-outgoing e)
    ∙ cong (nextLayer .fst) (sym p) ∙ nextLayer-after-step c

  image-from-lift : (e : S.Middle .fst) (c : C .fst)
    → step .fst c ≡ boundary .fst e
    → Σ[ x ∈ SH.Homology .fst ] d2 x ≡ TH.class (layer-cycle c)
  image-from-lift e c p = SH.class (cycle-from-lift e c p) ,
    d2-compute (cycle-from-lift e c p) c p

-- The two lower stages needed for the geometric base-case argument. These
-- are finite LES data, with the vanishing zeroth relative group explicit.
record LowerDiagram (window : SecondaryWindow ℓ) : Type (ℓ-suc ℓ) where
  open SecondaryWindow window
  private
    module S = H.ShortComplex source
  field
    D0 D1 E0 : AbGroup ℓ
    lower0 : AbGroupHom D1 D0
    lower1 : AbGroupHom B D1
    boundary0 : AbGroupHom E0 D1
    exact-at-D1 : (d : D1 .fst)
      → lower0 .fst d ≡ FB.zero-of D0
      → PT.∥ Σ[ e ∈ E0 .fst ] (boundary0 .fst e ≡ d) ∥₁
    exact-at-B : (d : B .fst)
      → lower1 .fst d ≡ FB.zero-of D1
      → PT.∥ Σ[ e ∈ S.Middle .fst ] (boundary .fst e ≡ d) ∥₁
    E0-vanishes : (e : E0 .fst) → e ≡ FB.zero-of E0

module FiniteBaseCase (window : SecondaryWindow ℓ) (lower : LowerDiagram window) where
  open SecondaryWindow window
  open LowerDiagram lower
  open Construction window

  diagram : FB.FiniteBaseData ℓ
  diagram = record
    { D0 = D0 ; D1 = D1 ; D2 = B ; D3 = C ; E0 = E0
    ; E1 = S.Middle ; Q2 = S.Outgoing
    ; i₀ = lower0 ; i₁ = lower1 ; i₂ = step
    ; boundary0 = boundary0 ; boundary1 = boundary ; q2 = nextLayer
    ; exact-at-D1 = exact-at-D1 ; exact-at-D2 = exact-at-B
    ; q2-after-i₂ = nextLayer-after-step ; E0-vanishes = E0-vanishes
    }

  finite-base-d2-image : (c : C .fst)
    → lower0 .fst (lower1 .fst (step .fst c)) ≡ FB.zero-of D0
    → PT.∥ Σ[ x ∈ SH.Homology .fst ] (d2 x ≡ TH.class (layer-cycle c)) ∥₁
  finite-base-d2-image c killed = PT.map
    (λ { (e , boundary-e , cycle-e) → image-from-lift e c (sym boundary-e) })
    (FB.finite-base diagram c killed)
