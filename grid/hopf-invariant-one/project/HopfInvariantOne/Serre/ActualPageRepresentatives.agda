{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.ActualPageRepresentatives where

-- An explicit class history at fixed bidegree. A passage to the next
-- page gives a cycle proof and the equality with its *literal* quotient
-- class. This relation is preserved by the proved derived page morphism.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import HopfInvariantOne.Serre.StableExactCouple using (Couple)
open import HopfInvariantOne.Serre.StableCoupleNaturality using (Morphism)
import HopfInvariantOne.Serre.IteratedStableExactCouple as Iter
import HopfInvariantOne.Serre.DerivedStableExactCouple as Derived
import HopfInvariantOne.Serre.DerivedStableNaturality as Natural

module Step {ℓ} (C : Couple 0 ℓ) (r N q t : ℕ) where
  module P = Iter.Construction C using (module Page; page; differential)
  module D = Derived.Construction (P.page r) using (module T; actual-quotient)
  Before = P.Page.Layer r (suc N) (suc q) (suc t)
  After = P.Page.Layer (suc r) N q t
  d = P.differential r (suc N) (suc q) (suc t)

  record Continues (x : Before .fst) (y : After .fst) : Type ℓ where
    field
      closed : isInKer d x
      representative : D.actual-quotient N q t .fst .fst (D.T.H.class N q t (x , closed)) ≡ y

module MapStep {ℓ} {C D : Couple 0 ℓ} (f : Morphism C D) (r N q t : ℕ) where
  module M = Natural.Pages f using (map)
  module S = Step C r N q t
  module T = Step D r N q t
  module K = Natural.Construction (M.map r) using (module R; derived-layer-compute)
  prev = Morphism.layer (M.map r) (suc N) (suc q) (suc t)
  next = Morphism.layer (M.map (suc r)) N q t

  abstract
    preserve : ∀ x y → S.Continues x y → T.Continues (prev .fst x) (next .fst y)
    preserve x y passage .T.Continues.closed = K.R.Triangle.Map.onCycles N q t (x , S.Continues.closed passage) .snd
    preserve x y passage .T.Continues.representative =
      sym (K.derived-layer-compute N q t (S.D.T.H.class N q t (x , S.Continues.closed passage)))
      ∙ cong (next .fst) (S.Continues.representative passage)

module At {ℓ} (C : Couple 0 ℓ) (p b : ℕ) where
  module P = Iter.Construction C using (module Page)
  q : ℕ → ℕ
  q = λ t → 3 + (t + p)
  N : ℕ → ℕ
  N = λ t → q t + b
  Entry : ℕ → ℕ → AbGroup ℓ
  Entry = λ r t → P.Page.Layer r (N t) (q t) t
  module Hop (r t : ℕ) = Step C r (N t) (q t) t using (Continues)

  module History (original : (t : ℕ) → Entry 0 t .fst) where
    Reached : ∀ r t → Entry r t .fst → Type ℓ
    Reached zero t x = original t ≡ x
    Reached (suc r) t y = Σ[ x ∈ Entry r (suc t) .fst ] Reached r (suc t) x × Hop.Continues r t x y

module Maps {ℓ} {C D : Couple 0 ℓ} (f : Morphism C D) (p b : ℕ) where
  module S = At C p b
  module T = At D p b
  module M = Natural.Pages f using (map)
  map : ∀ r t → AbGroupHom (S.Entry r t) (T.Entry r t)
  map = λ r t → Morphism.layer (M.map r) (S.N t) (S.q t) t
  module From (original : ∀ t → S.Entry 0 t .fst) where
    module Src = S.History original
    module Tgt = T.History (λ t → map 0 t .fst (original t))
    preserve : ∀ r t x → Src.Reached r t x → Tgt.Reached r t (map r t .fst x)
    preserve zero t x path = cong (map 0 t .fst) path
    preserve (suc r) t y (x , history , passage) = map r (suc t) .fst x , preserve r (suc t) x history ,
      MapStep.preserve f r (S.N t) (S.q t) t x y passage
