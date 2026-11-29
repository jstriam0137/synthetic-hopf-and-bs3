{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Polar.NormalBitComparison where

-- The existing inverse-sides bit is true exactly at the positive normal
-- vertex, including the transport of a marked axis identification.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary
import Cubical.Data.Empty as Empty
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.BS3.Physical.NormalBits as N

module Coordinates (A : Type₀) (L : A → Type₀) (i : A) (decide : Discrete A)
  (sides : (Bool ⊎ L i) ≃ ((j : S.OtherAxis A i) → L (j .fst))) where
  module Bit = N.Coordinates A L i decide sides using (read; normal-bit; normal-vertex)
  private
    Side : A → Type₀
    Side m = (j : S.OtherAxis A m) → L (j .fst)
    only-true : (x : Bool ⊎ L i) → Bit.read x ≡ true → x ≡ inl true
    only-true (inl true) p = refl
    only-true (inl false) p = Empty.rec (false≢true p)
    only-true (inr s) p = Empty.rec (false≢true p)

  true-complete : (v : S.Incidence.Vertex A L) → Bit.normal-bit v ≡ true → v ≡ Bit.normal-vertex true
  true-complete (inl v) p = Empty.rec (false≢true p)
  true-complete (inr (inr f)) p = Empty.rec (false≢true p)
  true-complete (inr (inl (m , u))) p with decide m i
  ... | no _ = Empty.rec (false≢true p)
  ... | yes q = cong {B = λ _ → S.Incidence.Vertex A L}
    (λ (x : S.Incidence.Edge A L) → inr (inl x)) (ΣPathP (q , toPathP readback))
    where
    w : Side i
    w = subst Side q u
    readback : w ≡ sides .fst (inl true)
    readback = sym (secEq sides w) ∙ cong (sides .fst) (only-true (invEq sides w) p)
