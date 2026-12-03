{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderHomologyRegrade where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substCommSlice; substComposite)
open import Cubical.Data.Nat using (ℕ; isSetℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
import HopfInvariantOne.Comparison.Homology as H

module At (A I : H.ShortComplex ℓ-zero) (B : ℕ → H.ShortComplex ℓ-zero) (first : H.ChainMap A I)
  (d : ℕ) (second : H.ChainMap I (B d)) where
  private
    module L = H.Construction A using (Homology; Cycles; class)
    module V (n : ℕ) = H.Construction (B n) using (Homology; Cycles; class)
    module C = H.Induced first using (onCycles; onHomologyHom)
    module D = H.Induced second using (onCycles; onHomologyHom)
    Z : ℕ → Type₀
    Z n = V.Cycles n .fst
    M : ℕ → Type₀
    M n = AbGroupHom L.Homology (V.Homology n)
    E : ℕ → Type₀
    E n = H.ShortComplex.Middle (B n) .fst
  actual : M d
  actual = compGroupHom C.onHomologyHom D.onHomologyHom
  module To {j : ℕ} (p : d ≡ j) where
    map : M j
    map = subst M p actual
    on-cycles : L.Cycles .fst → Z j
    on-cycles x = subst Z p (D.onCycles (C.onCycles x))
    abstract
      on-class : ∀ x → map .fst (L.class x) ≡ V.class j (on-cycles x)
      on-class x = sym (substCommSlice M (λ n → V.Homology n .fst) (λ n m → m .fst (L.class x)) p actual)
        ∙ substCommSlice Z (λ n → V.Homology n .fst) V.class p (D.onCycles (C.onCycles x))
      on-middle : ∀ x → on-cycles x .fst ≡ subst E p (H.ChainMap.onMiddle second .fst (H.ChainMap.onMiddle first .fst (x .fst)))
      on-middle x = sym (substCommSlice Z E (λ _ z → z .fst) p (D.onCycles (C.onCycles x)))
  module Read (G : AbGroup ℓ-zero) where
    Read : ℕ → Type₀
    Read n = AbGroupHom (V.Homology n) G
    abstract
      compose : {j : ℕ} (p : j ≡ d) (v : Read j) →
        compGroupHom (To.map (sym p)) v ≡ compGroupHom actual (subst Read p v)
      compose {j} p v = J (λ d′ q → (f : M d′) → compGroupHom (subst M (sym q) f) v ≡ compGroupHom f (subst Read q v))
        (λ f → cong₂ compGroupHom (transportRefl f) (sym (transportRefl v))) p actual

parallel-cast : (F : ℕ → Type₀) {i j k : ℕ} (a : i ≡ j) (b : j ≡ k) (c : i ≡ k) (x : F i) →
  subst F b (subst F a x) ≡ subst F c x
parallel-cast F a b c x = sym (substComposite F a b x) ∙ cong (λ z → subst F z x) (isSetℕ _ _ _ _)
