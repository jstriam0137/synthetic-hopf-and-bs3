{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenSixTrace where

-- Double suspension is still an equivalence on π₂₂(S¹¹).
-- The boundary of any class in π₂₄(S¹³) can therefore be read
-- off from the boundary of the identity on S¹³.
open import AdditiveAdjunction using (module On)
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (bot□)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import SevenFibreHopf using (module Source)
open import SevenRestriction using (encode; u)

import JamesCupLift
import SixthFibre
import Cubical.HITs.SetTruncation as ST
open S using (∣_∣₂)
open IsGroupHom
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SevenRestriction using (encode; u)
open import SixteenSixExact using (A₆; Y)
open import SixteenSixDouble using (E₆)
open import ElevenStability using (eleven)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
import DoubleSuspensionBoundary
import SixBinaryHalves
import SixthImage
import StemSeven.EtaPre as Pre
open import ElevenHighKernel using (E₁₀)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import ZetaDescent using (onto-ten)

module W = SixthImage.W
attach = π'∘∙Hom 21 W.w
private
  module Cup = JamesCupLift.At 4
  id₁₃ : π' 13 (S₊∙ 13)
  id₁₃ = ∣ idfun∙ _ ∣₂

module At (h : Cup.James) (p : Cup.Agreement encode u h) where
  open SixthFibre.On h p using (module D; module G; module F; connected)
  module B = DoubleSuspensionBoundary.On h
  include = G.A→B 21
  path : (x : fst A₆) → Type₀
  path x = isInIm (compGroupHom attach include) (fst include x)
  private
    k = fst (B.δ 10) id₁₃
    adj = fst (Source.adj 21)

    abstract
      square : (x : fst A₆) → fst E₆ x ≡ Iso.fun adj (fst (F.fib→A 21) (fst include x))
      square = S.elim (λ _ → S.isSetPathImplicit) λ f →
        cong ∣_∣₂ (bot□ {A = S₊∙ 6} 21 f)
        ∙ cong (fst (Source.up 21)) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      choose : isInIm (G.A→B 10) k
      choose = G.Ker-B→fib⊂Im-A→B 9 k (isContr→isProp
        (connected-pi'-contractible {A = G.fib} 9 (isConnectedSubtr 12 5 connected)) _ _)

      reduce : (a : π' 11 (S₊∙ 6)) → (z : fst Y) →
        isInIm attach (S.rec S.squash₂ (λ f → fst (π'∘∙Hom 21 f) z) a)
      reduce = S.elim (λ _ → isProp→isSet (λ _ _ → funExt (λ _ → T.squash₁ _ _))) λ w z →
        T.rec T.squash₁ (λ { (v , t) → subst (λ q → isInIm attach (fst (π'∘∙Hom 21 w) q))
          t (suspended w v) }) (onto-ten z)
        where
        suspended : (w : S₊∙ 11 →∙ S₊∙ 6) → (v : π' 21 (S₊∙ 10)) →
          isInIm attach (fst (π'∘∙Hom 21 w) (fst E₁₀ v))
        suspended w = S.elim (λ _ → isProp→isSet T.squash₁) λ v →
          let f = Pre.With.At.by v (S₊∙ 6) in
          T.map (λ { (n , q) → (n ℤ[ Y ]· fst E₁₀ ∣ v ∣₂) ,
            homPresℤ· attach (fst E₁₀ ∣ v ∣₂) n ∙ sym (homPresℤ· f W.square n) ∙ cong (fst f) q })
            (W.kernel→multiple ∣ w ∣₂ (SixteenSixDouble.Section.zero w))

      given : (z : fst Y) → isInIm (compGroupHom attach include)
        (fst (B.δ 21) (fst (fst eleven) z))
      given = S.elim (λ _ → isProp→isSet T.squash₁) λ z →
        T.rec T.squash₁ (λ { (a , t) → T.map
          (λ { (y , r) → y , cong (fst include) r ∙ agree z a
            ∙ cong (S.map (_∘∙ z)) t ∙ sym (B.natural z id₁₃)
            ∙ cong (fst (B.δ 21)) (cong ∣_∣₂ (∘∙-idˡ _)) }) (reduce a ∣ z ∣₂) }) choose
        where
        agree : (z : S₊∙ 22 →∙ S₊∙ 11) → (a : π' 11 (S₊∙ 6)) →
          fst include (S.rec S.squash₂ (λ f → fst (π'∘∙Hom 21 f) ∣ z ∣₂) a) ≡
          S.map (_∘∙ z) (fst (G.A→B 10) a)
        agree z = S.elim (λ _ → S.isSetPathImplicit) λ w → cong ∣_∣₂ (sym (∘∙-assoc D.j w z))

  abstract
    trace : (x : fst A₆) → isInKer E₆ x → path x
    trace x e = T.rec T.squash₁ (λ { (v , t) →
      T.map (λ { (y , r) → y , r ∙ cong (fst (B.δ 21)) (secEq (fst eleven) v) ∙ t })
        (given (invEq (fst eleven) v)) })
      (B.exact 21 (fst include x)
        (isoFunInjective adj _ _ (sym (square x) ∙ e ∙ sym (pres1 (snd (Source.up 21))))))
