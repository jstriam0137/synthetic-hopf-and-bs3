{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.NaturalIteratedConeFields where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path using (compPath→Square; compPathr-cancel)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib; cofib∙; inl; inr; push)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.NaturalTotalConeFields as Total
import HopfInvariantOne.Geometry.NaturalTotalConeTriangle as Rot

module Coind {ℓ : Level} {A B : Type ℓ} (f : A → B) (E : cofib f → Type ℓ) where
  Data = Σ[ z ∈ E (inl tt) ] Σ[ m ∈ ((b : B) → E (inr b)) ]
         ((a : A) → PathP (λ i → E (push a i)) z (m (f a)))
  rec : Data → (x : cofib f) → E x
  rec (z , m , h) (inl tt) = z
  rec (z , m , h) (inr b) = m b
  rec (z , m , h) (push a i) = h a i
  mapping : Iso Data ((x : cofib f) → E x)
  Iso.fun mapping = rec
  Iso.inv mapping t = t (inl tt) , (λ b → t (inr b)) , (λ a i → t (push a i))
  Iso.ret mapping _ = refl
  Iso.sec mapping t = funExt λ { (inl tt) → refl ; (inr b) → refl ; (push a i) → refl }

module At {ℓ : Level} {A B C D : Pointed ℓ}
  (f : A →∙ B) (g : A →∙ C) (u : B →∙ D) (v : C →∙ D) (s : u ∘∙ f ≡ v ∘∙ g) where
  module S = Total.At f g u v s
  V = cofib (v .fst)
  private
    at : (a : typ A) → u .fst (f .fst a) ≡ v .fst (g .fst a)
    at a i = s i .fst a
  relative = Cof.cofiber-map (f .fst) (v .fst) (g .fst) (u .fst) at
  Itr = cofib∙ relative
  module Vertex (a : typ A) where
    private
      c = g .fst a
      e : Path V (inr (u .fst (f .fst a))) (inr (v .fst c))
      e = cong inr (at a)
      r : Path V (inl tt) (inr (v .fst c))
      r = push c
      p = r ∙ sym e
      box : Square p r refl e
      box = compPath→Square {p = refl} {q = e} {r = p} {s = r} (sym (lUnit r) ∙ sym (compPathr-cancel e r))
      source target : singl (inl {f = λ (_ : typ C) → tt} {g = v .fst} tt)
      source = _ , p
      target = _ , r
      triangle : source ≡ target
      triangle i = e i , box i
      turn = Rot.At.rotation V (inl tt) source target triangle
    open Rot.At.Cells.Rotation turn public using () renaming (iso to rotate; natural to natural)
  module For (Z : Pointed ℓ) where
    module F = S.For Z
    module Inner = Coind (v .fst) (λ _ → typ Z)
    module Outer (m : V → typ Z) = Coind (f .fst) (λ x → pt Z ≡ m (relative x))
    Closed = Σ[ i ∈ Inner.Data ] Outer.Data (Inner.rec i)
    closed : Iso Closed (Cof.ConeData relative Z)
    closed = Σ-cong-iso Inner.mapping (λ i → Outer.mapping (Inner.rec i))
    Fiber : singl (pt Z) → Type ℓ
    Fiber (z , e) = Σ[ m ∈ (typ D → typ Z) ]
      Σ[ l ∈ ((b : typ B) → pt Z ≡ m (u .fst b)) ]
      Σ[ r ∈ ((c : typ C) → z ≡ m (v .fst c)) ]
      ((a : typ A) → PathP (λ i → pt Z ≡ Inner.rec (z , m , r) (relative (push a i))) e (l (f .fst a)))
    reorder : Iso (Σ (singl (pt Z)) Fiber) Closed
    Iso.fun reorder ((z , e) , m , l , r , k) = (z , m , r) , e , l , k
    Iso.inv reorder ((z , m , r) , e , l , k) = (z , e) , m , l , r , k
    Iso.sec reorder _ = refl
    Iso.ret reorder _ = refl
    center : Iso (Fiber (pt Z , refl)) Closed
    center = compIso (invIso (Σ-contractFstIso (isContrSingl (pt Z)))) reorder
    corner : Iso F.Data (Fiber (pt Z , refl))
    corner = Σ-cong-iso-snd λ m → Σ-cong-iso-snd λ l → Σ-cong-iso-snd λ r →
      iso (λ k a → Iso.fun (Vertex.rotate a (Inner.rec (pt Z , m , r)) (l (f .fst a))) (k a))
          (λ k a → Iso.inv (Vertex.rotate a (Inner.rec (pt Z , m , r)) (l (f .fst a))) (k a))
          (λ k → funExt λ a → Iso.sec (Vertex.rotate a (Inner.rec (pt Z , m , r)) (l (f .fst a))) (k a))
          (λ k → funExt λ a → Iso.ret (Vertex.rotate a (Inner.rec (pt Z , m , r)) (l (f .fst a))) (k a))
    mapping : Iso F.Data (Itr →∙ Z)
    mapping = compIso corner (compIso center (compIso closed (Cof.cofiberMappingIso relative Z)))
