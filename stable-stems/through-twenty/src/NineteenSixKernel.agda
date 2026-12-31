{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenSixKernel where

-- The two ninth-stem products factor through η. The remaining
-- generator is read by the raised μ-bracket. This supplies the
-- last input to the Whitehead shuffle and the binary kernel bound.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST

private module NineteenMuSix where
  -- For a map f : S¹⁶ → S⁶ whose η-product is zero or W₆ν², the two
  -- η-products in stem nine die and fμ lies on the W₆σ² midpoint.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import StableStems.Range using (module Stem)
  open import LowProducts using (η; ν·ν)
  open import SuspensionComposition using (iterate; module Post)
  open import NineteenMuInputs using (d; g; post-eta; module Mu; module Inv; up; lifted)
  open import NineteenMuVariation using (module A; G; Either; Small; negative; along; closed; variation)
  open import NineteenSquareLine using (A₁₁)
  open import NineteenSquareToda using (a; module Short; vanishes; values)
  import NineteenSquareToda as Square
  open import SixthTrace using (module W)
  open import SixthCriterion using (wν²)
  open import MuClassification using (Candidate; exists)
  open import SplitKernel using (a₃)
  open import NineProducts using (by-η)
  import NineClassification
  open NineClassification.Basis using (stable; first; second)
  import NineSpectrumEta as Eta
  import EighthClassification as Eight
  import CubeGeneration
  import MooreToda
  import HigherStems.TodaNaturality as Natural
  import HigherStems.TodaNullVariation as Variation
  import TodaCoset
  open ST using (∣_∣₂)
  open IsGroupHom

  private
    module K = GroupTheory G using (invInv)
    module Through (f : S₊∙ 16 →∙ S₊∙ 6) (r : S₊∙ 11 →∙ S₊∙ 6)
      (hit : ∣ f ∘∙ post-eta ∣₂ ≡ ∣ r ∘∙ a ∣₂)
      (small : (u : fst A₁₁) → Short.Member u → Either (fst (π'∘∙Hom 24 r) u)) where
      module J = TodaCoset.For (r ∘∙ a) d g using (difference; post; pre)
      module L = Natural.Post r a d g using (candidate; class-map)
      module B = Natural.Post f post-eta d g using (member)
      module V = Variation.SameLeftClass (f ∘∙ post-eta) (r ∘∙ a) d g using (module Target; member)
      post = π'∘∙Hom 24 f
      read = compGroupHom up post
      module Inv₀ = GroupStr (snd (Stem.G 9 0))
      D : fst (Stem.G 9 0) → Type₀
      D x = Small (fst read x)

      abstract
        dies : (x : π' 25 (S₊∙ 17)) → isInKer J.post x
        dies = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong ∣_∣₂ (∘∙-assoc r a u) ∙ cong (fst (π'∘∙Hom 24 r)) (vanishes ∣ u ∣₂)
          ∙ pres1 (snd (π'∘∙Hom 24 r))

        after : (x : fst G) → V.Target.Member x → Small x
        after x b = T.rec T.squash₁ (λ c → T.rec T.squash₁ (λ { (v , w , t) →
          T.map (λ q → subst Either t (closed (fst J.pre v)
            (L.class-map (fst c) A.· fst J.post w) q (closed (L.class-map (fst c))
            (fst J.post w) (small (fst c) (snd c)) (inl (dies w))))) (variation v) })
          (J.difference (L.candidate c) (x , b))) Square.exists

        third : (x : fst (Stem.G 9 0)) → Mu.Member (Inv.inv (fst up x)) → D x
        third x b = T.map (λ q → subst Either
          (cong A.inv (presinv (snd post) (fst up x)) ∙ K.invInv (fst read x)) (negative (fst post (Inv.inv (fst up x))) q))
          (after (fst post (Inv.inv (fst up x))) (V.member hit (fst post (Inv.inv (fst up x)))
            (B.member (Inv.inv (fst up x)) b)))

        factor : (v : π' 25 (S₊∙ 17)) → isInKer post (ST.map (post-eta ∘∙_) v)
        factor = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong ∣_∣₂ (sym (∘∙-assoc f post-eta u)) ∙ cong (ST.map (_∘∙ u)) hit ∙ dies ∣ u ∣₂

        product : (x : fst (Stem.G 8 0)) → D (fst by-η x)
        product x = T.∣ inl (cong (fst read) (sym (Eta.commute x))
          ∙ cong (fst post) (Post.natural 19 11 10 (η 8) 5 (fst (fst (Stem.stabilize 8 2)) x))
          ∙ factor (fst (fst (Stem.stabilize 8 7)) x)) ∣₁

        add : (x y : fst (Stem.G 9 0)) → D x → D y → D (Inv₀._·_ x y)
        add x y = T.map2 (λ p q → subst Either (sym (pres· (snd read) x y)) (closed (fst read x) (fst read y) p q))

        generate : (c : Candidate) (x : fst (Stem.G 9 0)) → D x
        generate c = CubeGeneration.generate (stable c) D T.∣ inl (pres1 (snd read)) ∣₁ add
          (subst D (sym (first c)) (product Eight.ν̄)) (subst D (sym (second c)) (product Eight.ση))
          (third (fst (fst (stable c)) a₃) (lifted (fst (fst (stable c)) a₃)
            (transport (sym (MooreToda.Chart.coordinates c a₃)) refl)))

        all : (x : fst (Stem.G 9 5)) → Small (fst post x)
        all x = subst (λ u → Small (fst post u)) (secEq (fst (Stem.stabilize 9 5)) x)
          (T.rec T.squash₁ (λ c → generate c (invEq (fst (Stem.stabilize 9 5)) x)) exists)

    zero = const∙ (S₊∙ 11) (S₊∙ 6)
    abstract
      trivial : (u : fst A₁₁) → isInKer (π'∘∙Hom 24 zero) u
      trivial = ST.elim (λ _ → ST.isSetPathImplicit) λ x → cong ∣_∣₂ (constantPointed≡ (zero ∘∙ x) refl)

  abstract
    bound : (f : S₊∙ 16 →∙ S₊∙ 6) →
      (∣ f ∘∙ post-eta ∣₂ ≡ 1π' 17) ⊎ (∣ f ∘∙ post-eta ∣₂ ≡ wν²) →
      (x : fst (Stem.G 9 5)) → Small (fst (π'∘∙Hom 24 f) x)
    bound f (inl p) = Through.all f zero (p ∙ sym (cong ∣_∣₂ (constantPointed≡ (zero ∘∙ a) refl)))
      (λ v _ → inl (trivial v))
    bound f (inr p) = Through.all f W.w (p ∙ cong (fst (π'∘∙Hom 16 W.w)) (sym (ν·ν 3)))
      (λ v b → along v (values v b))

open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (ν)
open import NineteenMuInputs using (post-eta)
open import NineteenMuVariation using (Small)
open import NineteenSixBound using (module Kernel)
import SixthNuSigmaEta

import NineteenNineProductBound
import NineteenWhiteheadBound
import NineteenSixBound

abstract
  high : (x : π' 25 (S₊∙ 16)) → Small (fst (π'∘∙Hom 24 (ν 1 ∘∙ σ 0)) x)
  high = NineteenMuSix.bound (ν 1 ∘∙ σ 0) (SixthNuSigmaEta.products (ν 1) (σ 0) ST.∣ post-eta ∣₂)

  all : (x : π' 25 (S₊∙ 9)) → Small (fst (π'∘∙Hom 24 (ν 1)) x)
  all = NineteenNineProductBound.Given.bound high

  kernel : Kernel.BoundAt 16
  kernel = NineteenSixBound.upper (NineteenWhiteheadBound.Given.bound all)
