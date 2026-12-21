{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphericalQuotient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos; abs)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemSeven.NineRunExcision using (up)
open import HopfKernel.AttachmentKernel using (post-surjective)
import FibreConeExcision as Ex
open IsGroupHom
open S using (∣_∣₂)
open import JoinDegree using (degreeComp; degreeComp'; degree)
open import Cubical.Foundations.Equiv using (isEquiv; isPropIsEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
import FreeScalar

-- A section of a collapse onto a sphere suffices, even if the given
-- equivalence of the cofiber with that sphere has no computation rule.
abstract
  split : (d : ℕ) {X : Type₀} → X ≃ S₊ (suc d) →
    (f : S₊ (suc d) → X) (g : X → S₊ (suc d)) → ((x : S₊ (suc d)) → g (f x) ≡ x) → isEquiv f
  split d e f g p = T.rec (isPropIsEquiv f) (λ q → isoToIsEquiv (iso f g
    (λ x → sym (retEq e _) ∙ cong (invEq e)
      (cong (fst e ∘ f ∘ g) (sym (retEq e x)) ∙ funExt⁻ q (fst e x)) ∙ retEq e x) p))
      (FreeScalar.equal d (u ∘ v) (idfun _) (degreeComp (suc d) u v
        ∙ sym (degreeComp' (suc d) v u) ∙ cong (degree (suc d))
          (funExt λ y → cong g (retEq e (f y)) ∙ p y)))
    where
    u v : S₊ (suc d) → S₊ (suc d)
    u = fst e ∘ f
    v = g ∘ invEq e

module At (d : ℕ) {A X : Pointed₀} (a : A →∙ X)
    (low : isConnected 12 (typ A)) (high : isConnectedFun 8 (fst a))
    (e : P.cofib (fst a) ≃ S₊ (suc d))
    (p : typ X → S₊ (suc d)) (k : S₊ (suc d))
    (q : (x : typ A) → k ≡ p (fst a x))
    (s : S₊∙ (suc d) →∙ X) (sec : (x : S₊ (suc d)) → p (fst s x) ≡ x) where
  module E = Ex.Attachment 16 11 7 refl low a high
  private
    r : typ E.Y → S₊ (suc d)
    r (P.inl _) = k
    r (P.inr x) = p x
    r (P.push x i) = q x i
    h = E.j ∘∙ s
    H = π'∘∙Hom 16 E.j
    L = π'∘∙Hom 16 a
    R = π'∘∙Hom 16 s
    module G = GroupStr (snd (π'Gr 16 X))
    module C = GroupStr (snd (π'Gr 16 E.Y))

    abstract
      onto : isSurjective (compGroupHom R H)
      onto x = T.map (λ { (v , t) → v , natural v ∙ t })
        (post-surjective 16 h (isEquiv→isConnected _ (split d e (fst h) r sec) 18) x)
        where
        natural : (z : π' 17 (S₊∙ (suc d))) → fst H (fst R z) ≡ fst (π'∘∙Hom 16 h) z
        natural = S.elim (λ _ → S.isSetPathImplicit) λ u → cong ∣_∣₂ (sym (∘∙-assoc E.j s u))

  abstract
    kill : {V : Group₀} (t : GroupHom (π'Gr 16 X) V) →
      ((x : π' 17 A) → isInKer t (fst L x)) →
      ((x : π' 17 (S₊∙ (suc d))) → isInKer t (fst R x)) →
      (x : π' 17 X) → isInKer t x
    kill {V} t l b x = T.rec (D.is-set _ _) (λ { (v , w) → T.rec (D.is-set _ _)
      (λ { (y , z) → sym (cong (fst t) (G.·IdR _))
        ∙ cong (fst t) (cong (x G.·_) (sym (G.·InvL (fst R v)))
          ∙ G.·Assoc _ _ _ ∙ cong (G._· fst R v) (sym z))
        ∙ pres· (snd t) _ _ ∙ cong₂ D._·_ (l y) (b v) ∙ D.·IdR _ })
      (E.kernel (x G.· G.inv (fst R v)) (pres· (snd H) _ _
        ∙ cong (fst H x C.·_) (presinv (snd H) (fst R v) ∙ cong C.inv w) ∙ C.·InvR _)) })
      (onto (fst H x))
      where module D = GroupStr (snd V)
