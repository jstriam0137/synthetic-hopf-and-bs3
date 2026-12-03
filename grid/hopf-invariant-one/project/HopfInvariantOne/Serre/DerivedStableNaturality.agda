{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.DerivedStableNaturality where

-- Transport the concrete image/homology morphism to the actual opaque
-- page construction. In particular, naturality of its third arrow
-- respects the original Whitehead-index transport, not an assumed square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
open import HopfInvariantOne.Serre.StableExactCouple using (Couple; advance)
open import HopfInvariantOne.Serre.StableCoupleNaturality using (Morphism; module Laws)
import HopfInvariantOne.Serre.DerivedStableConcreteNaturality as Concrete
import HopfInvariantOne.Serre.IteratedStableExactCouple as Iter

private
  by-representatives : ∀ {ℓ ℓ'} {X Y : Type ℓ} (e : X ≃ Y) (P : Y → Type ℓ')
    → (∀ x → P (e .fst x)) → ∀ y → P y
  by-representatives e P prove y = subst P (secEq e y) (prove (invEq e y))

module Construction {r : ℕ} {ℓ} {C D : Couple r ℓ} (f : Morphism C D) where
  module R = Concrete.Construction f
  module A = R.A
  module B = R.B
  module S = Couple A.derived
  module T = Couple B.derived

  absolute : ∀ N q t → AbGroupHom (S.Absolute N q t) (T.Absolute N q t)
  absolute N q t = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (A.actual-image N q t)))
    (compGroupHom (R.absolute N q t) (GroupEquiv→GroupHom (B.actual-image N q t)))

  layer : ∀ N q t → AbGroupHom (S.Layer N q t) (T.Layer N q t)
  layer N q t = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (A.actual-quotient N q t)))
    (compGroupHom (R.layer N q t) (GroupEquiv→GroupHom (B.actual-quotient N q t)))

  abstract
    absolute-on-image : ∀ N q t x → absolute N q t .fst (A.actual-image N q t .fst .fst x)
      ≡ B.actual-image N q t .fst .fst (R.absolute N q t .fst x)
    absolute-on-image N q t x = cong (λ z → B.actual-image N q t .fst .fst (R.absolute N q t .fst z))
      (retEq (A.actual-image N q t .fst) x)

    layer-on-quotient : ∀ N q t x → layer N q t .fst (A.actual-quotient N q t .fst .fst x)
      ≡ B.actual-quotient N q t .fst .fst (R.layer N q t .fst x)
    layer-on-quotient N q t x = cong (λ z → B.actual-quotient N q t .fst .fst (R.layer N q t .fst z))
      (retEq (A.actual-quotient N q t .fst) x)

    step-square : ∀ N q t x → absolute N q t .fst (S.step N q t .fst x)
      ≡ T.step N q t .fst (absolute N (suc q) t .fst x)
    step-square N q t = by-representatives (A.actual-image N (suc q) t .fst) _ λ x →
      cong (absolute N q t .fst) (A.step-compute N q t x)
      ∙ absolute-on-image N q t (A.step N q t .fst x)
      ∙ cong (B.actual-image N q t .fst .fst) (R.step-square N q t x)
      ∙ sym (B.step-compute N q t (R.absolute N (suc q) t .fst x))
      ∙ cong (T.step N q t .fst) (sym (absolute-on-image N (suc q) t x))

    connecting-square : ∀ N q t x → layer N q t .fst (S.connecting N q t .fst x)
      ≡ T.connecting N q t .fst (absolute N q t .fst x)
    connecting-square N q t = by-representatives (A.actual-image N q t .fst) _ λ x →
      cong (layer N q t .fst) (A.connecting-compute N q t x)
      ∙ layer-on-quotient N q t (A.connecting N q t .fst x)
      ∙ cong (B.actual-quotient N q t .fst .fst) (R.connecting-square N q t x)
      ∙ sym (B.connecting-compute N q t (R.absolute N q t .fst x))
      ∙ cong (T.connecting N q t .fst) (sym (absolute-on-image N q t x))

    inclusion-square : ∀ N q t x → absolute (suc N) (advance (suc r) q) t .fst (S.inclusion N q t .fst x)
      ≡ T.inclusion N q t .fst (layer N q t .fst x)
    inclusion-square N q t = by-representatives (A.actual-quotient N q t .fst) _ λ x →
      cong (absolute (suc N) idx t .fst) (A.inclusion-compute N q t x)
      ∙ absolute-on-image (suc N) idx t (subst AS shift (A.T.derived-boundary N q t .fst x))
      ∙ cong (B.actual-image (suc N) idx t .fst .fst)
          (sym (substCommSlice AS BS (λ u → R.image (suc (suc N)) (suc u) (suc t) .fst)
             shift (A.T.derived-boundary N q t .fst x))
           ∙ cong (subst BS shift) (R.boundary-square N q t x))
      ∙ sym (B.inclusion-compute N q t (R.layer N q t .fst x))
      ∙ cong (T.inclusion N q t .fst) (sym (layer-on-quotient N q t x))
      where
      idx : ℕ
      idx = advance (suc r) q
      shift : suc (r + suc q) ≡ suc (suc (r + q))
      shift = cong suc (+-suc r q)
      AS BS : ℕ → Type ℓ
      AS = λ u → A.Images.group (suc (suc N)) (suc t) (suc u) .fst
      BS = λ u → B.Images.group (suc (suc N)) (suc t) (suc u) .fst

    derived-map : Morphism A.derived B.derived
    derived-map .Morphism.absolute = absolute
    derived-map .Morphism.layer = layer
    derived-map .Morphism.step-square = step-square
    derived-map .Morphism.connecting-square = connecting-square
    derived-map .Morphism.inclusion-square = inclusion-square

    derived-absolute-compute : ∀ N q t x → Morphism.absolute derived-map N q t .fst (A.actual-image N q t .fst .fst x)
      ≡ B.actual-image N q t .fst .fst (R.absolute N q t .fst x)
    derived-absolute-compute = absolute-on-image

    derived-layer-compute : ∀ N q t x → Morphism.layer derived-map N q t .fst (A.actual-quotient N q t .fst .fst x)
      ≡ B.actual-quotient N q t .fst .fst (R.layer N q t .fst x)
    derived-layer-compute = layer-on-quotient

module Pages {ℓ} {C D : Couple 0 ℓ} (initial-map : Morphism C D) where
  module S = Iter.Construction C
  module T = Iter.Construction D

  map : (r : ℕ) → Morphism (S.page r) (T.page r)
  map zero = initial-map
  map (suc r) = Construction.derived-map (map r)

  differential-square : ∀ r N q t x → Morphism.layer (map r) (suc N) (advance r q) t .fst
    (S.differential r N q t .fst x)
    ≡ T.differential r N q t .fst (Morphism.layer (map r) N q t .fst x)
  differential-square r = Laws.differential-square (map r)
