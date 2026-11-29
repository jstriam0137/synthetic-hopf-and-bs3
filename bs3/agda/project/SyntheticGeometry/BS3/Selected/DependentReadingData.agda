{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.DependentReadingData where

-- Complete frame-and-cell readings. The first coordinate is retained
-- together with its dependent reader; all composition corrections use
-- the literal library witnesses rather than a chosen fixed-fibre path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.DependentReadComposition as Read
import SyntheticGeometry.BS3.Selected.DependentReadMap as Map

module Family {ℓA ℓB : Level} {A : Type ℓA} (B : A → Type ℓB) where
  Total = Σ A B
  Data : Total → Total → Type (ℓ-max ℓA ℓB)
  Data s t = Σ[ p ∈ fst s ≡ fst t ] (subst B p (snd s) ≡ snd t)

  from-path : {s t : Total} → s ≡ t → Data s t
  from-path h = cong fst h , Read.read B h

  assemble : {s t : Total} {p q : fst s ≡ fst t}
    {r : subst B p (snd s) ≡ snd t} {v : subst B q (snd s) ≡ snd t}
    (H : p ≡ q)
    → r ≡ cong (λ k → subst B k (snd s)) H ∙ v
    → Path (Data s t) (p , r) (q , v)
  assemble {s = s} {r = r} {v = v} H K = ΣPathP (H , toPathP
    (substInPathsR (cong (λ k → subst B k (snd s)) H) r
    ∙ cong (sym (cong (λ k → subst B k (snd s)) H) ∙_) K
    ∙ compPathl-cancel (sym (cong (λ k → subst B k (snd s)) H)) v))

  compose : {s t u : Total} → Data s t → Data t u → Data s u
  compose {s = s} (p , r) (q , v) = p ∙ q ,
    substComposite B p q (snd s) ∙ cong (subst B q) r ∙ v

  path-compose : {s t u : Total} (h : s ≡ t) (q : t ≡ u)
    → from-path (h ∙ q) ≡ compose (from-path h) (from-path q)
  path-compose h q = assemble (congFunct fst h q) (Read.composition B h q)

module Mapping {ℓA ℓB ℓD ℓC : Level} {A : Type ℓA} {D : Type ℓD}
  (B : A → Type ℓB) (C : D → Type ℓC) (e : A → D)
  (f : (a : A) → B a → C (e a)) where
  module Source = Family B
  module Target = Family C

  total : Source.Total → Target.Total
  total s = e (fst s) , f (fst s) (snd s)
  map : {s t : Source.Total} → Source.Data s t → Target.Data (total s) (total t)
  map {s = s} {t = t} (p , r) = cong e p ,
    substCommSlice B (C ∘ e) f p (snd s) ∙ cong (f (fst t)) r

  path-map : {s t : Source.Total} (h : s ≡ t)
    → Target.from-path (cong total h) ≡ map (Source.from-path h)
  path-map h i .fst = cong e (cong fst h)
  path-map h i .snd = Map.Construction.natural B (C ∘ e) f h i
