{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.NaturalIteratedConePost where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.NaturalIteratedConeFields as Cells

module At {ℓ : Level} {A B C D : Pointed ℓ}
  (f : A →∙ B) (g : A →∙ C) (u : B →∙ D) (v : C →∙ D) (s : u ∘∙ f ≡ v ∘∙ g) where
  module R = Cells.At f g u v s
  module S = R.S
  module Strict (Z : Pointed ℓ) (W : Type ℓ) (h : typ Z → W) (d : S.For.Data Z) where
    private
      Q : Pointed ℓ
      Q = W , h (pt Z)
      module X = R.For Z
      module Y = R.For Q
      m = d .fst
      l = d .snd .fst
      r = d .snd .snd .fst
      k = d .snd .snd .snd
      n = X.Inner.rec (pt Z , m , r)
      w = h (pt Z)
      l' : (b : typ B) → w ≡ h (m (u .fst b))
      l' = λ b → cong h (l b)
      r' : (c : typ C) → w ≡ h (m (v .fst c))
      r' = λ c → cong h (r c)
      d' : Y.F.Data
      d' = (λ x → h (m x)) , l' , r' , λ a i j → h (k a i j)
      n' = Y.Inner.rec (w , d' .fst , r')
      before : (x : cofib (f .fst)) → pt Z ≡ n (R.relative x)
      before = X.Outer.rec n (refl , l , λ a → Iso.fun (R.Vertex.rotate a n (l (f .fst a))) (k a))
      inner-point : (x : R.V) → h (n x) ≡ n' x
      inner-point (inl tt) = refl
      inner-point (inr d) = refl
      inner-point (push c i) = refl
      mid : (j : I) → R.V → W
      mid j x = inner-point x j
      cap : (j : I) (x : cofib (f .fst)) → w ≡ mid j (R.relative x)
      cap j = Y.Outer.rec (mid j) (refl , l' , λ a →
        Iso.fun (R.Vertex.rotate a (mid j) (l' (f .fst a))) (λ i k₀ → h (k a i k₀)))
      start : (x : cofib (f .fst)) → cong h (before x) ≡ cap i0 x
      start (inl tt) = refl
      start (inr b) = refl
      start (push a i) j = R.Vertex.natural a h n (l (f .fst a)) (k a) (~ j) i
      strict-map : (h , refl) ∘∙ Iso.fun X.mapping d ≡ Iso.fun Y.mapping d'
      strict-map = ΣPathP (Cof.extension-postcompose R.relative (pt Z) n before h , sym (rUnit refl))
        ∙ cong (Cof.cofiber-extension∙ R.relative w (mid i0)) (funExt start)
        ∙ (λ j → Cof.cofiber-extension∙ R.relative w (mid j) (cap j))
      adjust : d' ≡ S.Post.fields {Z = Z} {W = Q} (h , refl) d
      adjust j = d' .fst , (λ b → lUnit (l' b) j) , (λ c → lUnit (r' c) j) ,
        (λ a i → lUnit (λ k₀ → h (k a i k₀)) j)
    extends : (h , refl) ∘∙ Iso.fun X.mapping d ≡ Iso.fun Y.mapping (S.Post.fields {Z = Z} {W = Q} (h , refl) d)
    extends = strict-map ∙ cong (Iso.fun Y.mapping) adjust

  natural : {Z W : Pointed ℓ} (h : Z →∙ W) (d : S.For.Data Z) →
    h ∘∙ Iso.fun (R.For.mapping Z) d ≡ Iso.fun (R.For.mapping W) (S.Post.fields h d)
  natural {Z} {W} = →∙J (λ w h → (d : S.For.Data Z) →
    h ∘∙ Iso.fun (R.For.mapping Z) d ≡ Iso.fun (R.For.mapping (typ W , w)) (S.Post.fields h d))
    (Strict.extends Z (typ W))
