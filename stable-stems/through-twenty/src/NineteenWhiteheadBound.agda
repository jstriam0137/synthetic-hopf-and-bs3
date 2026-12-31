{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenWhiteheadBound where

-- The shuffle W₆ E(v) = −ν₆⟨η₉,2,v⟩ on every involution v absorbs
-- the short coordinate in the long one, regardless of the choice of lift.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HigherStems.ScalarComposition using (target-degree)
open import StemThree.FiniteFamilyBound using (ImageBound)
open import LowProducts using (ν; η)
open import ThreeByThree using (Period)
open import FourteenthDescent using (module Nine; nine; ten; A₉)
open import FourteenTwelfthSplit using (A₁₀; E₁₀; ten-inj)
open import NineteenSquareLine using (A₁₁; mark; first; twenty-five-eleven)
open import NineteenMuVariation using (attach; Either; Small; negative)
open import SixthTrace using (module W)
open import SixMooreValue using (d; module Triple)
import LongAxisCover
import NineSpectrumShuffle
open ST using (∣_∣₂)
open IsGroupHom

module Given (q : (x : π' 25 (S₊∙ 9)) → Small (fst (π'∘∙Hom 24 (ν 1)) x)) where
  private
    pre = π'∘∙Hom 23 d
    module At (v : S₊∙ 24 →∙ S₊∙ 10) where
      module J = NineSpectrumShuffle.At (ν 1) (η 6) d v
      abstract
        value : ∣ d ∘∙ v ∣₂ ≡ 1π' 24 → Small ∣ W.w ∘∙ suspMap 23 v ∣₂
        value p = T.rec2 T.squash₁ (λ { (a , b , t) c → T.map
          (λ s → subst Either (sym (J.With.shuffle a b c (isConnectedSubtr 3 4 (sphereConnected 6)))
            ∙ cong (ST.map (_∘∙ suspMap 23 v)) t) (negative (fst (π'∘∙Hom 24 (ν 1)) (J.R.value b c)) s)) (q (J.R.value b c)) })
          (transport (sym (Triple.Coset.B.agree W.square)) Triple.square)
          (Iso.fun ST.PathIdTrunc₀Iso p)

    abstract
      scale : (z : fst A₁₀) → fst pre z ≡ pos 2 ℤ[ A₁₀ ]· z
      scale z = T.rec (ST.squash₂ _ _) (λ { (x , p) → cong (fst pre) (sym p)
        ∙ lifted x ∙ cong (pos 2 ℤ[ A₁₀ ]·_) p }) (nine z)
        where
        lifted : (x : fst A₉) → fst pre (fst Nine.E x) ≡ pos 2 ℤ[ A₁₀ ]· fst Nine.E x
        lifted = ST.elim (λ _ → ST.isSetPathImplicit) λ u → target-degree u 2

      shuffle : (z : fst A₁₀) → isInKer pre z → Small (fst attach (fst E₁₀ z))
      shuffle = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt (λ _ → T.squash₁ _ _))) At.value

  abstract
    short : (x : fst A₁₁) → Period 2 A₁₁ x → Small (fst attach x)
    short x t = T.rec T.squash₁ (λ { (v , p) → subst (λ u → Small (fst attach u)) p
      (shuffle v (scale v ∙ ten-inj (pos 2 ℤ[ A₁₀ ]· v) (homPresℤ· E₁₀ v (pos 2)
        ∙ cong (pos 2 ℤ[ A₁₁ ]·_) p ∙ t))) }) (ten x)

  abstract
    bound : ImageBound 16 (fst attach)
    bound = LongAxisCover.At.bound 14 8 attach twenty-five-eleven first mark short
