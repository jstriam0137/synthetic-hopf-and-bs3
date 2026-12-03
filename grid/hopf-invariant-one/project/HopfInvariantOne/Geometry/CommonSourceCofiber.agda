{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CommonSourceCofiber where

-- Cofibers of the two arrows with a common source.  The induced map
-- cofiber(i) -> cofiber(f i) has cofiber equivalent to cofiber(f), and
-- the equivalence has the actual connecting-map computation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (Pushout; cofib; cofib∙; inl; inr; push)
open import Cubical.HITs.Pushout.Properties using (pushoutSwitchEquiv; module PushoutDistr)
open import Cubical.HITs.Susp.Base using (north; south; merid; suspFun∙)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberEquivalence as CofEquiv
import HopfInvariantOne.Geometry.PushoutCofiberEquivalence as PushoutCof

module Construction {ℓ : Level} {A B C : Type ℓ} (i : A → B) (f : B → C) where

  between : cofib i → cofib (f ∘ i)
  between = Cof.cofiber-map i (f ∘ i) (idfun A) f (λ _ → refl)

  private
    S : Type ℓ
    S = Pushout i (λ _ → tt)

    inclusion : B → S
    inclusion = inl

    Q : Type ℓ
    Q = Pushout f inclusion

    right : S → Q
    right = inr

    sourceEquiv : S ≃ cofib i
    sourceEquiv = pushoutSwitchEquiv

    targetIso : Iso Q (cofib (f ∘ i))
    targetIso = compIso (PushoutDistr.PushoutDistrIso f i (λ _ → tt))
      (equivToIso pushoutSwitchEquiv)

    arrow-square : (x : S)
      → Iso.fun targetIso (right x) ≡ between (sourceEquiv .fst x)
    arrow-square (inl b) = refl
    arrow-square (inr tt) = refl
    arrow-square (push a k) j = rUnit (push a) j (~ k)

    module P = PushoutCof.Construction f inclusion
    module E = CofEquiv.Construction right between sourceEquiv
      (isoToEquiv targetIso) arrow-square

  equivalence : cofib∙ f ≃∙ cofib∙ between
  equivalence = compEquiv∙ P.right-equivalence E.cofiberEquiv

  comparison : cofib∙ f →∙ cofib∙ between
  comparison = ≃∙map equivalence

  comparison-ambient : (c : C) → comparison .fst (inr c) ≡ inr (inr c)
  comparison-ambient c = refl

  private
    first-boundary : Cof.connecting∙ right ∘∙ P.right-map
      ≡ suspFun∙ inclusion ∘∙ Cof.connecting∙ f
    first-boundary = Cof.connecting-natural∙ f right inclusion inl (λ b → push b)

    second-boundary : Cof.connecting∙ between ∘∙ ≃∙map E.cofiberEquiv
      ≡ suspFun∙ (sourceEquiv .fst) ∘∙ Cof.connecting∙ right
    second-boundary = Cof.connecting-natural∙ right between (sourceEquiv .fst)
      (Iso.fun targetIso) arrow-square

    suspension-composite : suspFun∙ (sourceEquiv .fst) ∘∙ suspFun∙ inclusion
      ≡ suspFun∙ (inr {f = λ (_ : A) → tt} {g = i})
    suspension-composite = ΣPathP
      ((funExt λ { north → refl ; south → refl ; (merid b k) → refl })
        , sym (rUnit refl))

  connecting-square : Cof.connecting∙ between ∘∙ comparison
    ≡ suspFun∙ (inr {f = λ (_ : A) → tt} {g = i}) ∘∙ Cof.connecting∙ f
  connecting-square =
    sym (∘∙-assoc (Cof.connecting∙ between) (≃∙map E.cofiberEquiv) P.right-map)
    ∙ cong (_∘∙ P.right-map) second-boundary
    ∙ ∘∙-assoc (suspFun∙ (sourceEquiv .fst)) (Cof.connecting∙ right) P.right-map
    ∙ cong (suspFun∙ (sourceEquiv .fst) ∘∙_) first-boundary
    ∙ sym (∘∙-assoc (suspFun∙ (sourceEquiv .fst)) (suspFun∙ inclusion) (Cof.connecting∙ f))
    ∙ cong (_∘∙ Cof.connecting∙ f) suspension-composite


  -- The image of an actual cone path for every source point; the
  -- ambient map alone does not determine this calculation.
  module Cone (b : B) where
    private
      pre : Path (cofib right) (inl tt) (inr (right (inclusion b)))
      pre = push (inclusion b)
      incQ : Q → cofib right
      incQ = inr
      q-edge : Path Q (inl (f b)) (right (inclusion b))
      q-edge = push b
      correction : Path (cofib right) (inr (right (inclusion b))) (inr (inl (f b)))
      correction = cong incQ (sym q-edge)
    normal : Path (cofib between) (inl tt) (inr (inr (f b)))
    normal = push (inr b)
    computes : cong (comparison .fst) (push b) ≡ normal
    computes = cong-∙ (E.cofiberEquiv .fst .fst) pre correction
      ∙ sym (rUnit (normal ∙ refl)) ∙ sym (rUnit normal)
