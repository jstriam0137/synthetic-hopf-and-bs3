{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthBoundaryTrace where

-- A double-suspension boundary can be evaluated on the identity.
-- Whenever E₁₀ and E²₁₁ are onto, every E₆-kernel class is therefore
-- a Whitehead multiple after comparison with the James fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import SuspensionComposition using (iterate)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (bot□; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isSurjective)
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import SevenFibreHopf using (module Source)
import JamesCupLift
import SixthFibre
open S using (∣_∣₂)
open IsGroupHom
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import SevenRestriction using (encode; u; letter; one)
import SixteenSixDouble
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
import DoubleSuspensionBoundary
import SixthImage
import StemSeven.EtaPre as Pre
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)

module W = SixthImage.W

private
  module Cup = JamesCupLift.At 4
  id₁₃ : π' 13 (S₊∙ 13)
  id₁₃ = ∣ idfun∙ _ ∣₂

module At (n : ℕ) (onto-ten : isSurjective (suspMapπ'Hom {A = S₊∙ 10} n))
  (twice : isSurjective (iterate (suc n) 10 2))
  (h : Cup.James) (p : Cup.Agreement encode u h) where
  A₆ = π'Gr (suc n) (S₊∙ 6)
  Y = π'Gr (suc n) (S₊∙ 11)
  E₆ = suspMapπ'Hom {A = S₊∙ 6} (suc n)
  E₁₀ = suspMapπ'Hom {A = S₊∙ 10} n
  attach = π'∘∙Hom (suc n) W.w
  open SixthFibre.On h p using (module D; module G; module F; connected)
  module B = DoubleSuspensionBoundary.On h
  include = G.A→B (suc n)
  path : (x : fst A₆) → Type₀
  path x = isInIm (compGroupHom attach include) (fst include x)
  private
    k = fst (B.δ 10) id₁₃
    adj = fst (Source.adj (suc n))

    abstract
      square : (x : fst A₆) → fst E₆ x ≡ Iso.fun adj (fst (F.fib→A (suc n)) (fst include x))
      square = S.elim (λ _ → S.isSetPathImplicit) λ f →
        cong ∣_∣₂ (bot□ {A = S₊∙ 6} (suc n) f)
        ∙ cong (fst (Source.up (suc n))) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      choose : isInIm (G.A→B 10) k
      choose = G.Ker-B→fib⊂Im-A→B 9 k (isContr→isProp
        (connected-pi'-contractible {A = G.fib} 9 (isConnectedSubtr 12 5 connected)) _ _)

      reduce : (a : π' 11 (S₊∙ 6)) → (z : fst Y) →
        isInIm attach (S.rec S.squash₂ (λ f → fst (π'∘∙Hom (suc n) f) z) a)
      reduce = S.elim (λ _ → isProp→isSet (λ _ _ → funExt (λ _ → T.squash₁ _ _))) λ w z →
        T.rec T.squash₁ (λ { (v , t) → subst (λ q → isInIm attach (fst (π'∘∙Hom (suc n) w) q))
          t (suspended w v) }) (onto-ten z)
        where
        suspended : (w : S₊∙ 11 →∙ S₊∙ 6) → (v : π' (suc n) (S₊∙ 10)) →
          isInIm attach (fst (π'∘∙Hom (suc n) w) (fst E₁₀ v))
        suspended w = S.elim (λ _ → isProp→isSet T.squash₁) λ v →
          let f = Pre.With.At.by v (S₊∙ 6) in
          T.map (λ { (n , q) → (n ℤ[ Y ]· fst E₁₀ ∣ v ∣₂) ,
            homPresℤ· attach (fst E₁₀ ∣ v ∣₂) n ∙ sym (homPresℤ· f W.square n) ∙ cong (fst f) q })
            (W.kernel→multiple ∣ w ∣₂ (SixteenSixDouble.Section.zero w))

      given : (z : fst Y) → isInIm (compGroupHom attach include)
        (fst (B.δ (suc n)) (fst (iterate (suc n) 10 2) z))
      given = S.elim (λ _ → isProp→isSet T.squash₁) λ z →
        T.rec T.squash₁ (λ { (a , t) → T.map
          (λ { (y , r) → y , cong (fst include) r ∙ agree z a
            ∙ cong (S.map (_∘∙ z)) t ∙ sym (B.natural z id₁₃)
            ∙ cong (fst (B.δ (suc n))) (cong ∣_∣₂ (∘∙-idˡ _)) }) (reduce a ∣ z ∣₂) }) choose
        where
        agree : (z : S₊∙ (suc (suc n)) →∙ S₊∙ 11) → (a : π' 11 (S₊∙ 6)) →
          fst include (S.rec S.squash₂ (λ f → fst (π'∘∙Hom (suc n) f) ∣ z ∣₂) a) ≡
          S.map (_∘∙ z) (fst (G.A→B 10) a)
        agree z = S.elim (λ _ → S.isSetPathImplicit) λ w → cong ∣_∣₂ (sym (∘∙-assoc D.j w z))

  abstract
    trace : (x : fst A₆) → isInKer E₆ x → path x
    trace x e = T.rec T.squash₁ (λ { (v , t) →
      T.rec T.squash₁ (λ { (z , s) → T.map
        (λ { (y , r) → y , r ∙ cong (fst (B.δ (suc n))) s ∙ t })
        (given z) }) (twice v) })
      (B.exact (suc n) (fst include x)
        (isoFunInjective adj _ _ (sym (square x) ∙ e ∙ sym (pres1 (snd (Source.up (suc n)))))))
