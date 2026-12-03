{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SplitProjectionTracks where

-- Match the endpoint fields of the computed cone faces to the actual
-- *pointed* projection and the vertex path of the ambient computation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
open import Cubical.HITs.Wedge.Base using (proj⋁ₗ; proj⋁ᵣ)
import HopfInvariantOne.Geometry.SplitHeadConeFaces as Faces
import HopfInvariantOne.Geometry.RelativeVertexNormalization as Rel

private
  begin-track : ∀ {ℓ} {U V W : Type ℓ} (g : V → W) (f : U → V)
    {a b : U} {c : V} (p : a ≡ b) (q : f b ≡ c) →
    cong g (cong f (refl ∙ p) ∙ q) ≡ cong (λ z → g (f z)) p ∙ cong g q
  begin-track g f p q = cong-∙ g (cong f (refl ∙ p)) q
    ∙ cong (λ s → cong (λ z → g (f z)) s ∙ cong g q) (sym (lUnit p))
  end-track : ∀ {ℓ} {U V W : Type ℓ} (g : V → W) (f : U → V) {a b : U} (p : a ≡ b) →
    cong g (cong f (p ∙ refl) ∙ refl) ∙ refl ≡ cong (λ z → g (f z)) p
  end-track g f p = sym (rUnit _) ∙ cong (cong g) (sym (rUnit _)) ∙ cong (cong (λ z → g (f z))) (sym (rUnit p))

  adjust : ∀ {ℓ} {T : Type ℓ} {a b c d w : T}
    (l : a ≡ c) (r : b ≡ d) (p : a ≡ b) (q : c ≡ d)
    (u : c ≡ w) (l' : a ≡ w) (r' : b ≡ d)
    → l' ≡ l ∙ u → r' ≡ r → PathP (λ t → l t ≡ r t) p q
    → PathP (λ t → l' t ≡ r' t) p (sym u ∙∙ q ∙∙ refl)
  adjust l r p q u l' r' e h square =
    subst2 (λ L R → PathP (λ t → L t ≡ R t) p (sym u ∙∙ q ∙∙ refl))
      (sym e) (sym (rUnit r) ∙ sym h)
      (Rel.stack l r u refl p q (sym u ∙∙ q ∙∙ refl) square
        (doubleCompPath-filler (sym u) q refl))

module At {ℓ : Level} {A B C A' B' C' : Pointed ℓ}
  (f : A →∙ B) (f' : A' →∙ B') (g' : A' →∙ C')
  (a : A →∙ A') (b : B →∙ B') (c : C →∙ C') (t : A' →∙ C)
  (ls : b ∘∙ f ≡ f' ∘∙ a) (fac : c ∘∙ t ≡ g') where
  module K = Faces.Construction f f' g' a b c t ls fac
  module P = K.P
  module U = K.U
  module R = K.R
  private W = U.W.equivalence .fst .fst

  left-trailer = cong proj⋁ₗ (U.W.equivalence .snd)
  left-base : P.left-projection .snd ≡ cong K.split-left R.forward-base ∙ left-trailer
  left-base = begin-track proj⋁ₗ W R.forward-base (U.W.equivalence .snd)
  right-base : P.right-projection .snd ≡ cong K.split-right R.forward-base
  right-base = begin-track proj⋁ᵣ W R.forward-base (U.W.equivalence .snd) ∙ sym (rUnit _)
  left-end : (z : typ B') → P.left-normal-form (inl z) ≡ cong K.split-left (R.forward-left z)
  left-end z = end-track proj⋁ₗ W (R.forward-left z)
  right-end : (z : typ B') → P.right-normal-form (inl z) ≡ cong K.split-right (R.forward-left z)
  right-end z = end-track proj⋁ᵣ W (R.forward-left z)

  module Head (y : typ B) where
    module H = K.Head y
    p = H.H.src
    l = P.left-projection
    r = P.right-projection
    q = H.left-edge
    left = adjust (cong K.split-left R.forward-base) (cong K.split-left (R.forward-left (b .fst y)))
      (cong (l .fst) p) q left-trailer (l .snd) (P.left-normal-form (inl (b .fst y)))
      left-base (left-end (b .fst y)) H.incident
    right : PathP (λ t → r .snd t ≡ P.right-normal-form (inl (b .fst y)) t) (cong (r .fst) p) refl
    right = subst2 (λ L R → PathP (λ t → L t ≡ R t) (cong (r .fst) p) refl)
      (sym right-base) (sym (right-end (b .fst y))) H.nonincident
