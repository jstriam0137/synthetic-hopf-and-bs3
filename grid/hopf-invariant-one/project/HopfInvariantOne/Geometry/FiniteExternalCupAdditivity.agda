{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteExternalCupAdditivity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; module PlusBis)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Ring.Base
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
import Cubical.Homotopy.EilenbergMacLane.CupProduct as C
import HopfInvariantOne.Geometry.FiniteExternalCupComparison as Cup
import HopfInvariantOne.Geometry.AdditiveLoopRecognition as Whitehead

module Translation (G : AbGroup ℓ-zero) (d : ℕ) where
  shift : EM G d → Iso (EM G d) (EM G d)
  Iso.fun (shift a) x = a +[ d ]ₖ x
  Iso.inv (shift a) x = (-[ d ]ₖ a) +[ d ]ₖ x
  Iso.sec (shift a) x = assocₖ d a (-[ d ]ₖ a) x ∙ cong (λ z → z +[ d ]ₖ x) (rCancelₖ d a) ∙ lUnitₖ d x
  Iso.ret (shift a) x = assocₖ d (-[ d ]ₖ a) a x ∙ cong (λ z → z +[ d ]ₖ x) (lCancelₖ d a) ∙ lUnitₖ d x
  shuffle : (a b c e : EM G d) → (a +[ d ]ₖ b) +[ d ]ₖ (c +[ d ]ₖ e) ≡ (a +[ d ]ₖ c) +[ d ]ₖ (b +[ d ]ₖ e)
  shuffle a b c e = sym (assocₖ d a b (c +[ d ]ₖ e))
    ∙ cong (λ z → a +[ d ]ₖ z) (assocₖ d b c e ∙ cong (λ z → z +[ d ]ₖ e) (commₖ d b c) ∙ sym (assocₖ d c b e))
    ∙ assocₖ d a c (b +[ d ]ₖ e)

module Sum (Y : Type₀) (G : AbGroup ℓ-zero) (d : ℕ) where
  module S = Cup.Sum Y G d
  sums : (n : ℕ) (a b : F.Fin n → typ S.W) →
    S.total n (λ i → S.plus (a i) (b i)) ≡ S.plus (S.total n a) (S.total n b)
  sums zero a b = funExt λ _ → sym (lUnitₖ {G = G} d (0ₖ d))
  sums (suc n) a b = cong (S.plus (S.plus (a F.zero) (b F.zero))) (sums n (λ i → a (F.suc i)) (λ i → b (F.suc i)))
    ∙ funExt (λ y → Translation.shuffle G d (a F.zero y) (b F.zero y) (S.total n (λ i → a (F.suc i)) y) (S.total n (λ i → b (F.suc i)) y))

module At (Y : Type₀) (R : Ring ℓ-zero) (d n : ℕ) (p q : F.Fin n → ℕ)
  (degree : (i : F.Fin n) → (p i PlusBis.+' q i) ≡ d)
  (basis : (i : F.Fin n) → Y → EM (Ring→AbGroup R) (q i)) where
  module Cmp = Cup.At Y R d n p q degree basis
  G = Ring→AbGroup R
  P = Cup.Product.P Cmp.X
  private
    add-change : {k l : ℕ} (u : k ≡ l) (a b : EM G k) → subst (EM G) u (a +[ k ]ₖ b)
      ≡ subst (EM G) u a +[ l ]ₖ subst (EM G) u b
    add-change {k} = J (λ l u → (a b : EM G k) → subst (EM G) u (a +[ k ]ₖ b)
      ≡ subst (EM G) u a +[ l ]ₖ subst (EM G) u b) (λ a b → transportRefl (a +[ k ]ₖ b) ∙ sym (cong₂ _+ₖ_ (transportRefl a) (transportRefl b)))
  column-add : (i : F.Fin n) (a b : EM G (p i)) → Cmp.column i .fst (a +[ p i ]ₖ b) ≡ Cmp.S.plus (Cmp.column i .fst a) (Cmp.column i .fst b)
  column-add i a b = funExt λ y →
    cong (subst (EM G) (degree i)) (C.distrR⌣ₖ {G'' = R} (p i) (q i) a b (basis i y)) ∙ add-change (degree i) _ _
  source : typ P → typ P ≃ typ P
  source a = isoToEquiv (codomainIsoDep λ i → Translation.shift G (p i) (a i))
  origin : (a : typ P) → source a .fst (pt P) ≡ a
  origin a = funExt λ i → rUnitₖ (p i) (a i)
  target : typ P → typ Cmp.S.W ≃ typ Cmp.S.W
  target a = isoToEquiv (codomainIsoDep λ y → Translation.shift G d (Cmp.Φ .fst a y))
  additive : (a b : typ P) → Cmp.Φ .fst (source a .fst b) ≡ target a .fst (Cmp.Φ .fst b)
  additive a b = cong (Cmp.S.total n) (funExt λ i → column-add i (a i) (b i))
    ∙ Sum.sums Y G d n (λ i → Cmp.column i .fst (a i)) (λ i → Cmp.column i .fst (b i))
  module Recognition = Whitehead.At (Cmp.Φ .fst) (pt P) source origin target additive
