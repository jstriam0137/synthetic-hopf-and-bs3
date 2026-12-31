{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BarSigmaMirror where

-- A join comparison for ⟨σ²,η,ν⟩ at S⁴⁶.  On the reversed
-- side only the first entry has negative orientation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module BarSigmaMirrorAxes where
  -- Join representatives of σ²₁₄, η₁₆ and ν₁₄ to compare the two brackets on S⁴⁶.
  -- The only negative orientation occurs in the first reversed map.
  open import Cubical.Foundations.Function using (_∘_; idfun)
  open import Cubical.HITs.Join using (join→)
  open import Cubical.HITs.Susp using (north)
  open import Cubical.HITs.Sn.Base using (S₊; ptSn)
  open import SuspensionComposition using (S; module Along)
  open import SphereJoinRow using (module Vertical; horizontal; up)
  open import TodaMirror using (Mirror)
  open import ThreeFactorMirror using (module Adjacent)
  open Adjacent using (Null; split-left; split-right; joined)

  module At (a : S 27 →∙ S 13) (d : S 16 →∙ S 15) (s : S 16 →∙ S 13) where
    module D = Vertical 16 15 27 d refl refl (Along.ordinary 16 15 27 d) refl
    module E = Vertical 16 15 13 d refl refl (Along.ordinary 16 15 13 d) refl
    module G = Vertical 16 13 15 s refl refl (Along.ordinary 16 13 15 s) refl
    module R = Vertical 16 13 45 s refl refl (Along.ordinary 16 13 45 s) refl
    module L = Vertical 16 13 30 s refl refl (Along.ordinary 16 13 30 s) refl

    a₀ = up 27 13 15 a
    a₁ = up 27 13 16 a
    d₀ = up 16 15 16 d

    F = up 44 30 13 a₀
    K = up 45 31 16 a₁
    d₁ = up 45 44 13 D.positive
    d₂ = up 31 30 16 E.positive
    G₁ = R.positive
    G₂ = L.opposite

    private
      abstract
        left : (a₀ ∘∙ D.positive ≡ const∙ _ _) → Null (join→ (fst a) (fst d))
        left t = subst Null (sym (split-left (fst a) (fst d))) (transport
          (λ i → Null (horizontal 27 13 15 a (~ i) ∘ D.even 462 refl (~ i))) (north , λ x i → fst (t i) x))

        right : (G.positive ∘∙ d₀ ≡ const∙ _ _) → Null (join→ (fst d) (fst s))
        right t = subst Null (sym (split-right (fst d) (fst s))) (transport
          (λ i → Null (G.even 248 refl (~ i) ∘ horizontal 16 15 16 d (~ i))) (north , λ x i → fst (t i) x))

        inner : Null (join→ (fst a) (fst d)) → Null (join→ (fst d) (fst s)) →
          Mirror (join→ (fst a₀) (idfun _)) (join→ (fst D.positive) (idfun _))
            (join→ (idfun _) (fst s)) (join→ (idfun _) (fst s))
            (join→ (fst E.positive) (idfun _)) (join→ (fst a₁) (idfun _))
        inner l r = transport (λ i → Mirror
          (join→ (horizontal 27 13 15 a i) (idfun _)) (join→ (D.even 462 refl i) (idfun _))
          (join→ (idfun _) (fst s)) (join→ (idfun _) (fst s))
          (join→ (E.even 231 refl i) (idfun _)) (join→ (horizontal 27 13 16 a i) (idfun _)))
          (joined (fst a) (fst d) (fst s) north l r)

    abstract
      diagram : (p : a₀ ∘∙ D.positive ≡ const∙ _ _) (t : G.positive ∘∙ d₀ ≡ const∙ _ _) →
        Mirror (fst F) (fst d₁) (fst G₁) (fst G₂) (fst d₂) (fst K)
      diagram p q = transport (λ i → Mirror
          (horizontal 44 30 13 a₀ i) (horizontal 45 44 13 D.positive i) (R.even 713 refl i)
          (L.odd 480 refl i) (horizontal 31 30 16 E.positive i) (horizontal 45 31 16 a₁ i))
        (inner (left p) (right q))

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn using (sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; -Π; -π')
open import Cubical.Algebra.Group.Morphisms using (isInjective; module IsGroupHom)
open import SuspensionComposition using (S; raise; iterate; module Along)
open import JoinInterchange using (normalize-many)
open import TodaImageLift using (module Classes)
import IndexedSuspensions as I

import TodaMirror
open ST using (∣_∣₂)

module At (a : S 27 →∙ S 13) (d : S 16 →∙ S 15) (s : S 16 →∙ S 13) where
  module Ax = BarSigmaMirrorAxes.At a d s
  F = raise 27 13 32 a
  D = raise 16 15 44 d
  G = raise 16 13 47 s
  H = Ax.G₂
  E = raise 16 15 33 d
  K = raise 27 13 36 a
  module Target = TodaMirror.On
    (isConnectedSubtr 3 44 (sphereConnected 46))
    (isConnectedSubtr 3 58 (sphereConnected 60))
    (isConnectedSubtr 3 47 (sphereConnected 49))
    F D G H E K

  private
    abstract
      adjust : Ax.a₀ ∘∙ Ax.D.positive ≡ const∙ _ _ →
        Ax.G.positive ∘∙ Ax.d₀ ≡ const∙ _ _ → Target.Info
      adjust p q = transport (λ i → TodaMirror.Mirror
        (fst (normalize-many 27 13 32 a i)) (fst (normalize-many 16 15 44 d i))
        (fst (normalize-many 16 13 47 s i)) (fst H)
        (fst (normalize-many 16 15 33 d i)) (fst (normalize-many 27 13 36 a i))) (Ax.diagram p q)

      left : isInjective (iterate 45 30 15) → ∣ F ∘∙ D ∣₂ ≡ 1π' 61 →
        ∣ Ax.a₀ ∘∙ Ax.D.positive ∣₂ ≡ 1π' 46
      left inj p = cong ∣_∣₂ (cong₂ _∘∙_ (normalize-many 27 13 17 a) (normalize-many 16 15 29 d))
        ∙ Classes.zero-below 45 44 30 15 (raise 27 13 17 a) (raise 16 15 29 d) inj
          (cong ∣_∣₂ (sym (cong₂ _∘∙_
            (I.Maps.unpack 59 45 F _ (I.combine 27 13 17 15 a))
            (I.Maps.unpack 60 59 D _ (I.combine 16 15 29 15 d)))) ∙ p)

  abstract
    negative : ∣ H ∣₂ ≡ ∣ -Π (raise 16 13 32 s) ∣₂
    negative =
      let t = Along.ordinary 16 13 31 s in
      sym (Along.computes 47 44 1 (-Π t)) ∙ IsGroupHom.presinv (snd (iterate 47 44 1)) ∣ t ∣₂
        ∙ cong (-π' 48) (Along.computes 47 44 1 t ∙ cong ∣_∣₂ (normalize-many 16 13 32 s))

    compare : isInjective (iterate 45 30 15) → isContr (π' 35 (S 30)) →
      ∣ F ∘∙ D ∣₂ ≡ 1π' 61 → T.∥ Target.Result ∥₁
    compare inj trivial p = T.rec2 T.squash₁ (λ a b → Target.compare (adjust a b))
      (Iso.fun ST.PathIdTrunc₀Iso (left inj p))
      (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp trivial ∣ Ax.G.positive ∘∙ Ax.d₀ ∣₂ (1π' 35)))
